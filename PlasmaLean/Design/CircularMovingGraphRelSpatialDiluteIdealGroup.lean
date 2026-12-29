/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealWeak

/-! # Physical linear evolution and uniqueness in the diluted vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

variable {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']

def adjust (a : ℝ) : E × F' →L[ℝ] E × F' :=
  (ContinuousLinearMap.fst ℝ E F').prod (a • ContinuousLinearMap.snd ℝ E F')

theorem adjust_apply (a : ℝ) (z : E × F') : adjust a z = (z.1,a • z.2) := rfl

theorem adjust_left (ha : 0 < a) (z : E × F') : adjust a⁻¹ (adjust a z) = z := by
  simp only [adjust_apply,inv_smul_smul₀ ha.ne',Prod.mk.eta]

theorem adjust_right (ha : 0 < a) (z : E × F') : adjust a (adjust a⁻¹ z) = z := by
  simp only [adjust_apply,smul_inv_smul₀ ha.ne',Prod.mk.eta]

/-- A strongly continuous solution operator in physical variables. -/
def solve (a t : ℝ) : s.V × Velocity v L →L[ℝ] s.V × Velocity v L :=
  (adjust a⁻¹).comp ((orbit e pl t).comp (adjust a))

theorem solve_apply (a t : ℝ) (z : s.V × Velocity v L) :
    solve e pl a t z = adjust a⁻¹ (orbit e pl t (adjust a z)) := rfl

theorem solve_eq (ha : 0 < a) (t : ℝ) (z : s.V × Velocity v L) :
    adjust a (solve e pl a t z) = orbit e pl t (adjust a z) := adjust_right ha _

theorem weak_iff (ha : 0 < a) (x : s.V) (y : Velocity v L)
    (f : ℝ → s.V) (g : ℝ → Velocity v L) :
    Weak s pl a x y f g ↔ ∀ t, solve e pl a t (x,y) = (f t,g t) := by
  rw [weak_scale pl ha,Dilated.weak_iff e pl]
  apply forall_congr'
  intro t
  change orbit e pl t (adjust a (x,y)) = adjust a (f t,g t) ↔ _
  rw [← solve_eq e pl ha]
  exact (Function.LeftInverse.injective (adjust_left ha)).eq_iff

include e in
theorem unique (ha : 0 < a) (x : s.V) (y : Velocity v L) :
    ∃! w : ℝ → s.V × Velocity v L,
      Weak s pl a x y (fun t => (w t).1) (fun t => (w t).2) := by
  refine ⟨fun t => solve e pl a t (x,y),(weak_iff e pl ha _ _ _ _).mpr (fun _ => rfl),?_⟩
  intro w h
  exact funext fun t => ((weak_iff e pl ha _ _ _ _).mp h t).symm

theorem law (ha : 0 < a) (r t : ℝ) (z : s.V × Velocity v L) :
    solve e pl a (r+t) z = solve e pl a r (solve e pl a t z) := by
  rw [solve_apply,solve_apply,solve_eq e pl ha,(stable e pl (idx_pos ha)).law]

theorem energy_eq (ha : 0 < a) (z : s.V × Velocity v L) :
    total s L (adjust a z) / a^2 = energy s L a z := by
  simp only [total,energy,form,adjust_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  field_simp

theorem conservation (ha : 0 < a) (t : ℝ) (z : s.V × Velocity v L) :
    energy s L a (solve e pl a t z) = energy s L a z := by
  rw [← energy_eq ha,solve_eq e pl ha,Dilated.conservation,energy_eq ha]

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
