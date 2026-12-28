/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakReference
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLift

/-! # Keeping both physical jumps small under the spectral correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff

def SmallSheet (U₀ : ℝ) : CoilRequirement :=
  fun {_} {l} {_} {A B G H} _ _ =>
    (∀ q, ‖l • A q - l • B q‖/2 ≤ U₀) ∧ ∀ q, ‖l • G q - l • H q‖/2 ≤ U₀

private theorem stable_price {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set Y} {f : X × Y → ℝ} {x : X} {ρ : ℝ} (cp : IsCompact T)
    (c : Continuous f) (b : ∀ y ∈ T, ρ < f (x,y)) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ T, ρ < f (z,y) := by
  have sub : {x} ×ˢ T ⊆ {p | ρ < f p} := by
    rintro ⟨u,y⟩ ⟨rfl : u = x,hy⟩
    exact b y hy
  obtain ⟨U,V,op,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_lt continuous_const c) sub
  filter_upwards [op.mem_nhds (su (mem_singleton _))] with z hz y hy
  exact inc (show (z,y) ∈ U ×ˢ V from ⟨hz,sv hy⟩)

private theorem spectral_price : Continuous (Function.uncurry evaluated) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (f := fun (x : VectorModes × Plane) j => synthesis 18 (x.1 j) x.2)
  apply continuous_pi
  intro j
  have g : Continuous (fun x : VectorModes × Plane => (x.1 j,x.2)) :=
    ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
  exact (synthesis_joint (s := 18) (m := 0) (by norm_num)).continuous.comp g


theorem evaluated_price {A B : VectorModes} {l U₀ : ℝ}
    (base : ∀ q, ‖l • evaluated A q - l • evaluated B q‖ ≤ U₀) :
    ∀ᶠ X in 𝓝 (A,B), ∀ q, ‖l • evaluated X.1 q - l • evaluated X.2 q‖/2 ≤ (U₀+1)/2 := by
  let g (y : (VectorModes × VectorModes) × Plane) :=
    -‖l • evaluated y.1.1 y.2 - l • evaluated y.1.2 y.2‖
  have c : Continuous g :=
    (((spectral_price.comp (continuous_fst.fst.prodMk continuous_snd)).const_smul l).sub
      ((spectral_price.comp (continuous_fst.snd.prodMk continuous_snd)).const_smul l)).norm.neg
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have low : ∀ q ∈ angularCell, -(U₀+1) < g ((A,B),q) :=
    fun q _ => neg_lt_neg ((base q).trans_lt (by linarith))
  filter_upwards [stable_price cp c low] with X h q
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  have eq : p + (2*π*m,2*π*n) = q := by ext <;> simp [p,zsmul_eq_mul,mul_comm]
  have per (X : VectorModes) : evaluated X p = evaluated X q := by
    have a (z : Plane) : evaluated X (z+(2*π,0)) = evaluated X z := by
      rw [show z + (2*π,0) = (z.1+2*π,z.2) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).first z.1 z.2
    have b (z : Plane) : evaluated X (z+(0,2*π)) = evaluated X z := by
      rw [show z + (0,2*π) = (z.1,z.2+2*π) by ext <;> simp]
      ext j
      exact (synthesis_periodic (s := 18) (X j)).second z.1 z.2
    have t := periodic_add_int a b p m n
    rw [eq] at t
    exact t.symm
  rw [← per X.1,← per X.2]
  exact div_le_div_of_nonneg_right
    (neg_lt_neg_iff.mp (h p ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩)).le (by norm_num)

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
