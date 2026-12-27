/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetDerivative
public import PlasmaLean.Design.CircularMovingGraphRelGateBudget
public import PlasmaLean.Design.CircularMovingGraphRelGatePhysical

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

open RelJump Rel.Transfer
open Kernel.Local.Reaction (Parameters)

variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < masses i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

theorem spatial_int (r : Pulse a h masses pm k p D δ R x₀ u₀ u f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun z => (a.spatial t (f t) - ρ • f t : Total) z * eval (energy masses) t z) ν := by
  obtain ⟨C,cp,s⟩ := r.support
  have c := fun i => (smooth_energy masses pm i).continuous
  have n := moment_int c (w := a.net h δ t (f t)) (t:=t) cp
    ((s t ht).mono fun _ e j => (e j).2)
  have j := moment_int c (w := f t) (t:=t) cp ((s t ht).mono fun _ e j => (e j).1)
  have b := (generator_zero h δ (f t) _ (fun l z => by
    simp [eval,energy,Collision.H,multi_norm h δ l z]; rfl) j).1
  apply (n.sub b).congr
  filter_upwards [Lp.coeFn_add (a.spatial t (f t) - ρ • f t)
    ((multi h δ).generator 1 δ (f t))] with z e
  simp only [Pi.sub_apply,Source.net,a.split,e,Pi.add_apply,add_mul,add_sub_cancel_right]

theorem spatial_slice (a : Source q T ρ M N P G) (t : ℝ) (v : Total) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, (a.spatial t v - ρ • v : Total) (x,y) =
      (G t (atPoint v x) - ρ • atPoint v x : Cell) y := by
  filter_upwards [RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t v,
    RelFiber.curry_ae ENNReal.one_ne_top v,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (a.spatial t v) (ρ • v)),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul ρ v)] with x e c d j
  filter_upwards [e,c,d,j,Lp.coeFn_sub (G t (atPoint v x)) (ρ • atPoint v x),
    Lp.coeFn_smul ρ (atPoint v x)] with y a₁ a₂ a₃ a₄ a₅ a₆
  rw [a₃,Pi.sub_apply,a₄,Pi.smul_apply,a₅,Pi.sub_apply,a₆,Pi.smul_apply,atPoint,a₁,a₂]
  rfl

variable (s : Sensors) (b : Calibrated) (B : Parameters)
    {src : Source q T (B.loss+Sensors.shift B) M N P
      (combined B (s.theta b) (s.gain b B))}
    (r : Pulse src h masses pm k p D δ R x₀ u₀ u f)

def localLoss (v : Cell) := s.v.physicalGate b v * s.removed b B v

include r

theorem loss_integral {t : ℝ} (ht : t ∈ Icc 0 T) (cap : M+t*N ≤ s.v.M) :
    Integrable (fun x => localLoss s b B (atPoint (f t) x)) ∧
    moment (energy masses) t (src.spatial t (f t) - (B.loss+Sensors.shift B) • f t) =
      -(∫ x, localLoss s b B (atPoint (f t) x)) := by
  let F := fun z : Phase => (src.spatial t (f t) - (B.loss+Sensors.shift B) • f t : Total) z *
    eval (energy masses) t z
  have i : Integrable F (volume.prod Species.μ) := r.spatial_int ht
  have e : (fun x => ∫ y, F (x,y) ∂Species.μ) =ᵐ[volume]
      fun x => -localLoss s b B (atPoint (f t) x) := by
    filter_upwards [RelFiber.curry_box ENNReal.one_ne_top ((r.evolution.box t ht).mono cap),
      spatial_slice src t (f t)] with x a d
    change Box s.v.M (atPoint (f t) x) at a
    have g := s.combined_energy b B t a
    refine Eq.trans (Eq.trans ?_ g) ?_
    · apply integral_congr_ae
      filter_upwards [d] with y l
      unfold F
      rw [l]
      rfl
    unfold Sensors.loss localLoss
    rw [← show (s.theta b).value t (atPoint (f t) x) = _ from s.v.physicalGate_eq b t a]
    by_cases z : (s.theta b).value t (atPoint (f t) x) = 0
    · simp [z]
    rw [s.removed_eq b B a z]
  refine ⟨?_,?_⟩
  · exact (i.integral_prod_left.neg).congr (e.mono fun x l => by simp [l])
  change (∫ z, F z ∂volume.prod Species.μ) = _
  rw [integral_prod F i,integral_congr_ae e,integral_neg]

theorem controlled_derivative {t : ℝ} (ht : t ∈ Icc 0 T) (cap : M+t*N ≤ s.v.M) :
    HasDerivWithinAt (fun v => ‖u (projIcc 0 T p v)‖^2/2 + moment (energy masses) v (f v))
      (-(∫ x, localLoss s b B (atPoint (f t) x))) (Icc 0 T) t := by
  rw [← (loss_integral s b B r ht cap).2]
  exact r.energy_derivative ht

theorem controlled_loss {t : ℝ} (ht : t ∈ Icc 0 T) (cap : M+t*N ≤ s.v.M) :
    0 ≤ ∫ x, localLoss s b B (atPoint (f t) x) := by
  apply integral_nonneg_of_ae
  filter_upwards [RelFiber.curry_box ENNReal.one_ne_top ((r.evolution.box t ht).mono cap)] with x a
  change Box s.v.M (atPoint (f t) x) at a
  unfold localLoss
  rw [← show (s.theta b).value t (atPoint (f t) x) = _ from s.v.physicalGate_eq b t a]
  by_cases z : (s.theta b).value t (atPoint (f t) x) = 0
  · simp [z]
  rw [← s.removed_eq b B a z]
  exact mul_nonneg ((s.theta b).bound _ _).1 ((s.coldPower b B).bound _ _).1

theorem controlled_continuous (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) :
    ContinuousOn (fun t => ∫ x, localLoss s b B (atPoint (f t) x)) (Icc 0 T) := by
  obtain ⟨g,j,d,_,w⟩ := r.rates (smooth_energy masses pm)
  apply d.neg.continuousOn.congr
  intro t ht
  have a := (w t ht).1.trans (r.radial_source (fun i => (smooth_energy masses pm i).continuous)
    (fun _ _ _ _ _ e => by simp [energy,Collision.H,e]) ht)
  simp only [Pi.neg_apply,a,(loss_integral s b B r ht (cap t ht)).2,neg_neg]

theorem controlled_balance (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M) (t : MaxwellGroup.Window T) :
    ‖u t‖^2/2 + moment (energy masses) t (f t) +
      (∫ v in (0:ℝ)..t.val, ∫ x, localLoss s b B (atPoint (f v) x)) =
      ‖u₀‖^2/2 + moment (energy masses) 0 x₀ := by
  rw [r.energy_reaction t,add_assoc]
  have e : ∀ v ∈ uIcc 0 t.val, moment (energy masses) v
      (src.spatial v (f v) - (B.loss+Sensors.shift B) • f v) =
      -(∫ x, localLoss s b B (atPoint (f v) x)) := by
    intro v hv
    rw [uIcc_of_le t.property.1] at hv
    have a := Icc_subset_Icc_right t.property.2 hv
    exact (loss_integral s b B r a (cap _ a)).2
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_neg,neg_add_cancel,add_zero]

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
