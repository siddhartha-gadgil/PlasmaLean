/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamicSI
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionUnitary

/-! # Dynamical controls on the physical SI fixed-wall phase space -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L ε : ℝ} (pl : 0 < L)

/-- Physical pullback of the reference time evolution. -/
def orbit (t : ℝ) : s.V × Velocity v L →L[ℝ] s.V × Velocity v L :=
  run s.j (velocity pl v) L e.flow t

def displacement (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
    (pl : 0 < L) : s.V →L[ℝ] Velocity v L := place s.j (velocity pl v) L

include e in
theorem embedding :
    Function.Injective (displacement s pl) ∧ DenseRange (displacement s pl) := by
  let h := Homeomorph.smulOfNeZero L pl.ne' (α := Velocity v L)
  exact ⟨h.injective.comp ((velocity pl v).injective.comp e.injective),
    h.surjective.denseRange.comp
      ((velocity pl v).surjective.denseRange.comp e.dense (velocity pl v).continuous)
      h.continuous⟩

/-- The shifted graph norm in physical coordinates agrees with the complete
reference norm up to a positive constant. Its mass shift is inverse length squared. -/
theorem graph (x : s.V) :
    potential s L x + (L^2)⁻¹ * ‖displacement s pl x‖^2 = L^3 * ‖x‖^2 := by
  rw [displacement,place_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,velocity_sq,
    ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 pl.ne'),one_mul,potential]
  ring

include pl in
theorem potential_nonneg (x : s.V) : 0 ≤ potential s L x := by
  exact mul_nonneg (pow_nonneg pl.le _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
    ((s.j.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) s.bound)) 2))

theorem total_eq (z : s.V × Velocity v L) :
    total s L z = L^3 * energy u s (z.1,(velocity pl v).symm z.2) := by
  have a := velocity_sq pl v ((velocity pl v).symm z.2)
  rw [ContinuousLinearEquiv.apply_symm_apply] at a
  rw [total,a,potential,energy,mul_add]

theorem conservation (z : s.V × Velocity v L) (t : ℝ) :
    total s L (orbit e pl t z) = total s L z := by
  rw [total_eq pl,total_eq pl,orbit,run_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply,Prod.mk.eta,e.conservation]

theorem speed (z : s.V × Velocity v L) (t : ℝ) :
    ‖(orbit e pl t z).2‖^2 ≤ total s L z := by
  rw [← conservation e pl z t]
  exact le_add_of_nonneg_right (potential_nonneg pl _)

private theorem smul_app {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : ℝ) (f : X →L[ℝ] Y) (x : X) :
    (c • f) x = c • f x := rfl

/-- Including both plasma variations, the minimizing vacuum field, and both
divergences. All five are in L² on the physically dilated domains. -/
theorem bulk (he : 0 < ε) (z : s.V × Velocity v L) (t : ℝ) :
    let a := orbit e pl t z
    ‖a.2‖^2 + strainNorm (permeability ε) γ p q ‖Bcore e pl ε a.1‖
      ‖Bmiddle e pl ε a.1‖ ‖Bwall e pl ε a.1‖ ‖divCore e pl a.1‖ ‖divMiddle e pl a.1‖ ≤
        total s L z := by
  intro a
  rw [← conservation e pl z t]
  refine add_le_add_right ?_ _
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (e.strain.bound a.1) (pow_nonneg pl.le 3))
  simp only [Bcore,Bmiddle,Bwall,divCore,divMiddle,strainNorm,
    smul_app,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,field_sq,
    ← magnetic_match he]
  have k := magnetic_positive he
  have m := pulsePermeability_pos
  field_simp

theorem surface (z : s.V × Velocity v L) (t : ℝ) :
    let a := orbit e pl t z
    ‖innerHeight e L a.1‖^2 + ‖outerHeight e L a.1‖^2 ≤
      4*C*pulsePermeability/L * (total s L z - ‖a.2‖^2) := by
  intro a
  rw [← conservation e pl z t]
  change _ ≤ 4*C*pulsePermeability/L * (‖a.2‖^2 + potential s L a.1 - ‖a.2‖^2)
  simp only [innerHeight,outerHeight,smul_app,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,← mul_add,add_sub_cancel_left]
  refine le_trans (mul_le_mul_of_nonneg_left (e.normal.bound a.1) (sq_nonneg _)) (le_of_eq ?_)
  unfold potential
  field_simp

theorem characterization (x : s.V) (y : Velocity v L)
    (f : ℝ → s.V) (g : ℝ → Velocity v L) :
    Solution s.j (velocity pl v) L x y f g ↔ ∀ t, orbit e pl t (x,y) = (f t,g t) :=
  solve pl (velocity_sq pl v) e.flow

/-- Finite-time displacement increment. This estimate allows neutral drift. -/
theorem increment (z : s.V × Velocity v L) (t r : ℝ) :
    ‖displacement s pl (orbit e pl t z).1 - displacement s pl (orbit e pl r z).1‖ ≤
      √(total s L z) * |t-r| := by
  have a := (characterization e pl z.1 z.2 (fun t => (orbit e pl t z).1)
    (fun t => (orbit e pl t z).2)).mpr (fun _ => rfl)
  have b (t : ℝ) : ‖(orbit e pl t z).2‖ ≤ √(total s L z) :=
    Real.le_sqrt_of_sq_le (speed e pl z t)
  have d := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (a.du t).hasDerivWithinAt) (fun t _ => b t)
    (convex_univ (𝕜 := ℝ) (E := ℝ)) (mem_univ r) (mem_univ t)
  rw [Real.norm_eq_abs] at d
  exact d

/-- Completion for the unshifted physical energy, with all zero-energy
directions divided out. The dependence on the reference completion serves
only to supply a concrete Hilbert space for this quotient. -/
def Isometric (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
    (pl : 0 < L) (r : WaveGroup s.j) : Prop :=
  let d := unshifted s.j s.bound
  ∃ I : s.V × Velocity v L →L[ℝ] d.V, DenseRange I ∧
    (∀ z, ‖I z‖^2 = total s L z) ∧
    ∃ U : ℝ → d.V ≃ₗᵢ[ℝ] d.V,
      (∀ t z, U t (I z) = I (run s.j (velocity pl v) L r t z)) ∧
      (∀ x, U 0 x = x) ∧ (∀ a b x, U (a+b) x = U a (U b x)) ∧
      ∀ x, Continuous (fun t => U t x)

theorem isometric : Isometric s pl e.flow := by
  let d := unshifted s.j s.bound
  let P := (ContinuousLinearEquiv.refl ℝ s.V).prodCongr (velocity pl v).symm
  let k := √(L^3)
  have hk : 0 < k := by unfold k; positivity
  let h := Homeomorph.smulOfNeZero k hk.ne' (α := d.V)
  let J := d.i.mkContinuous 2 (phase_bound s.j d)
  let I := k • (J.comp P.toContinuousLinearMap)
  have i (z) : I z = k • d.i (z.1,(velocity pl v).symm z.2) := rfl
  obtain ⟨U,ur,u0,ua,uc⟩ := unitary_action s.j d e.flow
  refine ⟨I,?_,?_,fun t => U (L⁻¹*t),?_,?_,?_,?_⟩
  · exact h.surjective.denseRange.comp (d.dense.comp P.surjective.denseRange J.continuous)
      h.continuous
  · intro z
    rw [i,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,unshifted_norm s.j,total_eq pl]
    rw [show k^2 = L^3 from Real.sq_sqrt (by positivity)]
    rfl
  · intro t z
    rw [i,map_smul,ur,i,run_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply,Prod.mk.eta]
  · intro x
    change U (L⁻¹*0) x = x
    rw [mul_zero,u0]
  · intro a b x
    change U (L⁻¹*(a+b)) x = U (L⁻¹*a) (U (L⁻¹*b) x)
    rw [mul_add,ua]
  · intro x
    exact (uc x).comp (continuous_const.mul continuous_id)

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
