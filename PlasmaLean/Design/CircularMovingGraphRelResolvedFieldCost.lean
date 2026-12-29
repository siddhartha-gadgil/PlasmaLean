/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPulse
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorJoint

/-! # Field variation estimate in cones crossing the layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u₀ : MaxwellGroup.State}
  {u : History T} {L K C α : ℝ} {ψ : ℝ × Space → ℝ}
variable {V : ℝ → Cell} {ε τ J B : ℝ} {F : Space → Space}

namespace Departure
variable {δ₀ : ℝ}

theorem field_cone (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (mag : ∀ᵐ x, u₀ x = magnetic (F x)) (c : Space)
    (station : Departure u₀ c (J+τ) δ₀) (unit : k.UnitAt τ)
    (ph : 0 ≤ τ) (le : τ ≤ ε) (pr : T+ε ≤ J)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (ep : 0 < ε) :
    ∀ t ∈ Icc 0 T,

    ‖localization c (J+τ-t) (u (projIcc 0 T p t) - u₀)‖^2 ≤
      T^2 * (2*((((∫ z in ball c J ×ˢ univ, ‖f 0 z - value Y 0 z.2‖^2 ∂ν) +
        C*T^3*(2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*δ₀)) *
        Real.exp ((1+K+C*T^2*(2*flowCost q L))*T)) * flowCost q L +
        rim J ε * (CapLocal.ceiling q B L)^2)+2*δ₀) := by
  intro t ht
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,p⟩
  obtain ⟨initial,eq⟩ := phase_eq c J 0 (Sample.initial_square (r.evolution.box 0 h₀)) (mv 0 h₀) (v 0 h₀)
  rw [← eq]
  obtain ⟨ψ,smooth,s,pn,pu,inr,ext,bound⟩ := ramp c J T ep
  obtain ⟨_,i,j⟩ := pulse_bound r pd cy sy rad cost hk hc v ode off mv ov mag c
    station unit ph le pr budget smooth s pn pu inr ext bound
  have z : squareMass ψ f V 0 ≤ ∫ x in ball c J, distSq (atPoint (f 0) x) (V 0) := by
    unfold squareMass
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball c J)
      (fun x hx => by rw [ext 0 h₀ x (by simpa using hx),mul_zero])]
    exact integral_mono ((i 0 h₀).integrableOn) initial fun x =>
      mul_le_of_le_one_right (dist_pos ..) (pu 0 h₀ x)

  let D₀ := (∫ x in ball c J, distSq (atPoint (f 0) x) (V 0))
  let A := (D₀ + C*T^3*(2*(rim J ε * (CapLocal.ceiling q B L)^2)+2*δ₀)) *
        Real.exp ((1+K+C*T^2*(2*flowCost q L))*T)
  let Z := A * flowCost q L + rim J ε * (CapLocal.ceiling q B L)^2
  have nn : 0 ≤ 2*Z+2*δ₀ := by
    have dd := station.nonneg
    have nd : 0 ≤ D₀ := integral_nonneg fun _ => dist_pos ..
    have nf := flow_pos q L
    unfold Z A rim
    positivity
  have u' := r.evolution
  let J' := emission m q pm T u'.equation.cont
  rw [projIcc_of_mem p ht,u'.field.equation]
  refine (station.retarded ht.1 ((extend_cont p (k.drive J')).intervalIntegrable _ _)
    (w := fun _ => Z) continuousOn_const ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact (show 2*(t * Z) * t + 2*t^2*δ₀ = t^2 * (2*Z+2*δ₀) by ring).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) nn)
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  change ‖localization c (J+τ-s) (-k.source (current m q pm (f (projIcc 0 T p s).val)))‖^2 ≤ _
  rw [projIcc_of_mem p hs',map_neg,norm_neg]
  have o : ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f s y = 0 :=
    (off s hs').mono fun _ j l => j (not_le.mp (mt mem_closedBall_zero_iff.mpr l))
  have d : squareMass ψ f V s ≤ A :=
    (j s hs').trans (mul_le_mul_of_nonneg_right (add_le_add z le_rfl) (Real.exp_pos _).le)
  exact (shell_cost pm ((u'.box s hs').mono (budget s hs')) (mv s hs') o
    (ov s hs') (radial_zero pm q rad (v s hs')) c (J+τ-s) (J-ε-s) unit (fun x => ψ (s,x))
      (fun _ => pn _) (i s hs') (inr s hs')).trans
    (add_le_add (mul_le_mul_of_nonneg_right d (flow_pos q L))
      (mul_le_mul_of_nonneg_right (rim_bound c ph le pr hs') (sq_nonneg _)))


end Departure

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
