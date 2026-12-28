/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelCapStopPulse

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {k : MaxwellGroup.Kernel} {h T ρ M N L ε R B : ℝ}
    {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {u : History T} {f : ℝ → Total} {F : ℝ → Total → Total}
    {V : ℝ → Cell} {ψ : ℝ × Space → ℝ} {H : Space → Space}

def rim (R ε : ℝ) := 9*ε*(R+2*ε)^2 * volume.real (ball (0:Space) 1)

theorem rim_bound (c : Space) (ph : 0 ≤ h) (l : h ≤ ε)
    (b : T+ε ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    volume.real (ball c (R+h-t+h) \ ball c (R-ε-t)) ≤ rim R ε := by
  have x : 0 ≤ R-ε-t := by linarith [ht.2]
  have y : R-ε-t ≤ R+h-t+h := by linarith
  have d : Module.finrank ℝ Space = 3 := by simp
  rw [measureReal_sdiff (ball_subset_ball y) measurableSet_ball
      measure_ball_lt_top.ne,Measure.addHaar_real_ball _ _ (x.trans y),
    Measure.addHaar_real_ball _ _ x,d,← sub_mul,rim]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  let u := R+h-t+h
  let v := R-ε-t
  have uv : v ≤ u := y
  have lu : u ≤ R+2*ε := by unfold u; linarith [ht.1]
  have z : u-v ≤ 3*ε := by unfold u v; linarith
  change u^3-v^3 ≤ _
  rw [show u^3-v^3 = (u-v)*(u^2+u*v+v^2) by ring]
  have l' : u^2+u*v+v^2 ≤ 3*(R+2*ε)^2 := by
    have a : 0 ≤ v := x
    have e := pow_le_pow_left₀ (a.trans uv) lu 2
    nlinarith
  refine (mul_le_mul z l' (by have : 0 ≤ u := x.trans y; have : 0 ≤ v := x; positivity)
    (mul_nonneg (by norm_num) (ph.trans l))).trans_eq ?_
  ring

theorem maxwell (v : Evolution m q pm k p D ρ M N F x₀ u₀ u f)
    (mag : ∀ᵐ x, u₀ x = magnetic (H x)) (c : Space)
    (station : WaveZone.Stationary u₀ c (R+h)) (unit : k.UnitAt h)
    (ph : 0 ≤ h) (l : h ≤ ε) (b : T+ε ≤ R)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (zero : ∀ t ∈ Icc 0 T, cellFlow m q (V t) = 0)
    (pn : ∀ x, 0 ≤ ψ x) (pu : ∀ t ∈ Icc 0 T, ∀ x, ψ (t,x) ≤ 1)
    (inr : ∀ t ∈ Icc 0 T, ∀ x ∈ ball c (R-ε-t), ψ (t,x) = 1)
    (ext : ∀ t ∈ Icc 0 T, ∀ x ∉ ball c (R-t), ψ (t,x) = 0)
    (cont : ContinuousOn (squareMass ψ f V) (Icc 0 T))
    (j : ∀ t ∈ Icc 0 T, Integrable (fun x => distSq (atPoint (f t) x) (V t) * ψ (t,x)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, ‖(E k p u).val t x‖^2 * ψ (t,x)) ≤
      (∫ s in (0:ℝ)..t, squareMass ψ f V s * flowCost q L +
        rim R ε * (CapLocal.ceiling q B L)^2) * t := by
  let J := emission m q pm T v.equation.cont
  let G := MaxwellGroup.extend p (k.drive J)
  refine (electric_weight (U:=u (projIcc 0 T p t)) mag unit c (R-t)
    (fun x => ψ (t,x)) (fun x => pn _) (pu t ht) (ext t ht)).trans ?_
  rw [projIcc_of_mem p ht,v.field.equation,show R-t+h = R+h-t by ring]
  apply retarded_bound station ht.1 ((extend_cont p (k.drive J)).intervalIntegrable _ _)
    (((cont.mono (Icc_subset_Icc_right ht.2)).mul continuousOn_const).add continuousOn_const)
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  change ‖localization c (R+h-s) (G s)‖^2 ≤ _
  change ‖localization c (R+h-s) (-k.source (current m q pm (f (projIcc 0 T p s).val)))‖^2 ≤ _
  rw [projIcc_of_mem p hs',map_neg,norm_neg]
  exact (shell_cost pm ((v.box s hs').mono (budget s hs')) (mv s hs') (off s hs')
    (ov s hs') (zero s hs') c (R+h-s) (R-ε-s) unit (fun x => ψ (s,x)) (fun _ => pn _)
      (j s hs') (inr s hs')).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (rim_bound c ph l b hs') (sq_nonneg _)))
