/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestExterior
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunch

/-! # Neutral energy-controlled line launch from the two physical seeds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {q : Fin 6 → ℝ} {M P R Z b L e : ℝ}

/-- The actual L¹ momentum density represented by a compact thermal seed. -/
def seedCell (u : Seed q) : Cell :=
  (u.cont.integrable_of_hasCompactSupport u.compact).toL1 u.val

theorem seedCell_ae (u : Seed q) : ⇑(seedCell u) =ᵐ[Species.μ] u.val :=
  Integrable.coeFn_toL1 _

/-- All continuous moment probes are genuinely integrable, including
the unbounded physical charged-energy probe. -/
theorem seedCell_integrable (u : Seed q) {φ : Species.Momentum → ℝ} (c : Continuous φ) :
    Integrable (fun y => seedCell u y * φ y) Species.μ := by
  have j : Integrable (u.val * φ) Species.μ :=
    (u.cont.mul c).integrable_of_hasCompactSupport u.compact.mul_right
  apply j.congr
  filter_upwards [seedCell_ae u] with y h
  rw [h,Pi.mul_apply]

theorem seedCell_neutral (u : Seed (charges e)) :
    integralTest (Kinetic.chargeTest e) (seedCell u) = 0 := by
  refine Eq.trans ?_ u.neutral
  apply integral_congr_ae
  filter_upwards [seedCell_ae u] with y h
  rw [h,Kinetic.chargeTest]

theorem seedCell_supported {l : Seed q} (h : Fits l M P) (a : P ≤ L) :
    Kinetic.Supported L (seedCell l) := by
  filter_upwards [seedCell_ae l] with y j d
  exact j.trans ((h y).2 (fun u => d (closedBall_subset_closedBall a u)))

/-- Two pressure cells, with the very same sign and endpoint conventions
as the bounded three-dimensional launch. -/
def lineLaunch (l r : Seed q) (Z y : ℝ) : Cell :=
  if |y| ≤ Z then if y < 0 then seedCell l else seedCell r else 0

theorem lineLaunch_measurable (l r : Seed q) (Z : ℝ) :
    StronglyMeasurable (lineLaunch l r Z) := by
  exact StronglyMeasurable.ite (measurableSet_le continuous_id.abs.measurable measurable_const)
    (StronglyMeasurable.ite (measurableSet_lt measurable_id measurable_const)
      stronglyMeasurable_const stronglyMeasurable_const) stronglyMeasurable_const

theorem lineLaunch_vacuum (l r : Seed q) {y : ℝ} (a : Z < |y|) :
    lineLaunch l r Z y = 0 := by simp only [lineLaunch,a.not_ge,ite_false]

theorem lineLaunch_integrable (l r : Seed q) (Z y : ℝ) {φ : Species.Momentum → ℝ}
    (c : Continuous φ) : Integrable (fun u => lineLaunch l r Z y u * φ u) Species.μ := by
  unfold lineLaunch
  split
  · split
    · exact seedCell_integrable l c
    exact seedCell_integrable r c
  apply (integrable_zero _ _ _).congr
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with u h
  simp only [h,Pi.zero_apply,zero_mul]

theorem lineLaunch_supported {l r : Seed q} (h : Fits l M P) (j : Fits r M P) (a : P ≤ L)
    (Z : ℝ) : ∀ᵐ y, Kinetic.Supported L (lineLaunch l r Z y) := by
  filter_upwards with y
  unfold lineLaunch
  split
  · split
    · exact seedCell_supported h a
    exact seedCell_supported j a
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with u e _
  exact e

theorem lineLaunch_neutral (l r : Seed (charges e)) (Z : ℝ) :
    ∀ᵐ y, integralTest (Kinetic.chargeTest e) (lineLaunch l r Z y) = 0 := by
  filter_upwards with y
  unfold lineLaunch
  split
  · split
    · exact seedCell_neutral l
    exact seedCell_neutral r
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with u h
  simp only [h,Pi.zero_apply,zero_mul]

def launchCeiling (l r : Seed q) : ℝ :=
  max 0 (max (integralTest Kinetic.weight (seedCell l)) (integralTest Kinetic.weight (seedCell r)))

theorem launchCeiling_nonneg (l r : Seed q) : 0 ≤ launchCeiling l r := le_max_left _ _

theorem lineLaunch_energy (l r : Seed q) (Z : ℝ) :
    ∀ᵐ y, integralTest Kinetic.weight (lineLaunch l r Z y) ≤ launchCeiling l r := by
  filter_upwards with y
  unfold lineLaunch
  split
  · split
    · exact (le_max_left _ _).trans (le_max_right _ _)
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ (launchCeiling_nonneg l r)
  apply le_of_eq
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with u h
  simp only [h,Pi.zero_apply,zero_mul]

theorem lineLaunch_init (l r : Seed q) (wide : Z+1 ≤ R) (x : Space) (d : ‖lateral x‖ ≤ 1) :
    ⇑(lineLaunch l r Z (x 2)) =ᵐ[Species.μ] (fun y => init l r axis R Z (x,y)) := by
  have i : ⟪x,axis⟫ = x 2 := by simp [axis,coord,PiLp.inner_apply]
  by_cases a : |x 2| ≤ Z
  · have h : x ∈ band axis R Z := by
      have e := cylinder_norm (x:=x) (b:=Z+2) ⟨d,by linarith⟩
      exact ⟨mem_closedBall_zero_iff.mpr (by linarith),by simpa only [mem_ofPred_eq,i] using a⟩
    by_cases j : x 2 < 0
    · simp only [lineLaunch,a,j,ite_true]
      filter_upwards [seedCell_ae l] with y k
      exact k.trans (Seed.eq_inner l r (band axis R Z ∩ {y | ⟪y,axis⟫ < 0}) _ x ⟨h,i.trans_lt j⟩ y).symm
    simp only [lineLaunch,a,j,ite_true,ite_false]
    filter_upwards [seedCell_ae r] with y k
    exact k.trans (Seed.eq_outer l r (band axis R Z ∩ {y | ⟪y,axis⟫ < 0}) _ x ⟨h,fun u => j (i.symm.trans_lt u.2)⟩ y).symm
  have o : x ∉ band axis R Z := fun u => a (by simpa only [mem_ofPred_eq,i] using u.2)
  rw [lineLaunch_vacuum _ _ (not_le.mp a)]
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y k
  exact k.trans (Seed.eq_vacant l r (band axis R Z ∩ {y | ⟪y,axis⟫ < 0}) _ _ o inter_subset_left y).symm

/-- The cells of any L¹ representative of the prescribed launch agree
on the whole unit cylinder, even past both ends of the occupied slab. -/
theorem lineLaunch_actual {l r : Seed q} {x₀ : Total} (wide : Z+1 ≤ R)
    (a : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z) :
    ∀ᵐ x, ‖lateral x‖ ≤ 1 → atPoint x₀ x = lineLaunch l r Z (x 2) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top x₀,
    Measure.ae_ae_of_ae_prod a] with x j h d
  exact Lp.ext ((j.trans h).trans (lineLaunch_init l r wide x d).symm)

theorem lineLaunch_vac {l r : Seed q} {x₀ : Total} (wide : Z+1 ≤ R)
    (a : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z) (p : Z ≤ b-2) :
    ∀ᵐ x, ‖lateral x‖ ≤ 1 → b-2 < |x 2| → atPoint x₀ x = 0 ∧ lineLaunch l r Z (x 2) = 0 := by
  filter_upwards [lineLaunch_actual wide a] with x j d h
  have v := lineLaunch_vacuum l r (p.trans_lt h)
  exact ⟨(j d).trans v,v⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
