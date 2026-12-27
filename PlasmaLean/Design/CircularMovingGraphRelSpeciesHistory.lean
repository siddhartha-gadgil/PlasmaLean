/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesCausal
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSpatial

/-! # Field observations from smooth Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup
variable (k : MaxwellGroup.Kernel) {S : ℝ} (p : 0 ≤ S)

theorem field_sub (u v : MaxwellGroup.State) : k.observe (u-v) = k.observe u - k.observe v := by
  ext1 y
  rw [Pi.sub_apply]
  unfold MaxwellGroup.Kernel.observe
  rw [← integral_sub (k.observe_int u y) (k.observe_int v y)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x e
  rw [e,Pi.sub_apply,smul_sub]

theorem slope_joint :
    Continuous (fun w : Space × MaxwellGroup.State => fderiv ℝ (k.observe w.2) w.1) := by
  rw [continuous_iff_continuousAt]
  intro z
  have a := ((k.observe_smooth z.2).continuous_fderiv (by simp)).comp
    (continuous_fst : Continuous (Prod.fst : Space × MaxwellGroup.State → Space))
  refine a.continuousAt.tendsto.congr_dist ?_
  have b : Tendsto (fun w : Space × MaxwellGroup.State => k.slopeSize * ‖z.2 - w.2‖) (𝓝 z) (𝓝 0) := by
    simpa using (((continuous_const (y:=z.2)).sub
      (continuous_snd : Continuous (Prod.snd : Space × MaxwellGroup.State → MaxwellGroup.State))).norm.const_mul
        k.slopeSize).tendsto z
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) b
  have h := k.slope_bound (z.2 - w.2) w.1
  rw [field_sub, fderiv_sub ((k.observe_smooth _).differentiable (by simp) _)
    ((k.observe_smooth _).differentiable (by simp) _)] at h
  simpa [dist_eq_norm] using h

def readE : Fiber →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[(x 0).re,(x 1).re,(x 2).re]
      map_add' := by intros; ext i; fin_cases i <;> simp
      map_smul' := by intros; ext i; fin_cases i <;> simp }

def readB : Fiber →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[(x 3).re,(x 4).re,(x 5).re]
      map_add' := by intros; ext i; fin_cases i <;> simp
      map_smul' := by intros; ext i; fin_cases i <;> simp }

def sample (R : Fiber →L[ℝ] Space) (u : History S) : Field where
  val t y := R (k.observePath u (projIcc 0 S p t) y)
  cont := R.continuous.comp (k.observe_joint.comp
    (continuous_snd.prodMk ((u.continuous.comp continuous_projIcc).comp continuous_fst)))
  diff t := R.differentiable.comp ((k.observe_smooth (u (projIcc 0 S p t))).differentiable (by simp))
  joint := by
    let g := fun t => k.observe (u (projIcc 0 S p t))
    have eq (t : ℝ) (x : Space) : fderiv ℝ (R ∘ g t) x =
        R.comp (fderiv ℝ (g t) x) := by
      rw [fderiv_comp _ R.differentiableAt
        ((k.observe_smooth _).differentiable (by simp) _),R.fderiv]
    change Continuous (fun w : ℝ × Space => fderiv ℝ (R ∘ g w.1) w.2)
    simp_rw [eq]
    exact continuous_const.clm_comp ((slope_joint k).comp
      (continuous_snd.prodMk ((u.continuous.comp continuous_projIcc).comp continuous_fst)))
  bound := ‖R‖ * ((k.size + k.slopeSize) * ‖u‖)
  nonneg := by unfold MaxwellGroup.Kernel.size MaxwellGroup.Kernel.slopeSize; positivity
  size t x := by
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((k.observe_bound (u (projIcc 0 S p t)) x).trans ?_) (norm_nonneg _))
    exact mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (u.norm_coe_le_norm _) (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  deriv t x := by
    change ‖fderiv ℝ (R ∘ k.observe (u (projIcc 0 S p t))) x‖ ≤ _
    rw [fderiv_comp _ R.differentiableAt
      ((k.observe_smooth _).differentiable (by simp) _),R.fderiv]
    refine (R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((k.slope_bound _ _).trans ?_) (norm_nonneg _))
    exact mul_le_mul (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (u.norm_coe_le_norm _) (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def plus (A C : Field) : Field where
  val t x := A.val t x + C.val t x
  cont := A.cont.add C.cont
  diff t := (A.diff t).add (C.diff t)
  joint := by
    change Continuous (fun w : ℝ × Space => fderiv ℝ (A.val w.1 + C.val w.1) w.2)
    simp_rw [fderiv_add (A.diff _ _) (C.diff _ _)]
    exact A.joint.add C.joint
  bound := A.bound + C.bound
  nonneg := add_nonneg A.nonneg C.nonneg
  size t x := (norm_add_le _ _).trans (add_le_add (A.size t x) (C.size t x))
  deriv t x := by
    change ‖fderiv ℝ (A.val t + C.val t) x‖ ≤ _
    rw [fderiv_add (A.diff _ _) (C.diff _ _)]
    exact (norm_add_le _ _).trans (add_le_add (A.deriv t x) (C.deriv t x))

/-- Include a prescribed background field, for example an extension of the coil field. -/
def background (F : Space → Space) (c : ContDiff ℝ 1 F) (C : ℝ)
    (b : ∀ x, ‖F x‖ ≤ C) (d : ∀ x, ‖fderiv ℝ F x‖ ≤ C) : Field where
  val _ := F
  cont := c.continuous.comp continuous_snd
  diff _ := c.differentiable (by simp)
  joint := (c.continuous_fderiv (by simp)).comp continuous_snd
  bound := C
  nonneg := (norm_nonneg _).trans (b 0)
  size _ := b
  deriv _ := d

def E (u : History S) := sample k p readE u
def B (F : Field) (u : History S) := plus (sample k p readB u) F

theorem sample_dist (R : Fiber →L[ℝ] Space) (u v : History S) (t : ℝ) (y : Space) :
    dist ((sample k p R u).val t y) ((sample k p R v).val t y) ≤ ‖R‖ * (k.size * dist u v) := by
  let s := projIcc 0 S p t
  change dist (R (k.observe (u s) y)) (R (k.observe (v s) y)) ≤ _
  rw [dist_eq_norm,← map_sub,← Pi.sub_apply,← field_sub]
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((k.observe_bound _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _) (Real.sqrt_nonneg _)))
    (norm_nonneg _))

def modulus : ℝ := (‖readE‖ + ‖readB‖)*k.size

theorem compare (F : Field) (u v : History S) (t : ℝ) (y : Space) :
    dist ((E k p u).val t y) ((E k p v).val t y) +
    dist ((B k p F u).val t y) ((B k p F v).val t y) ≤ modulus k * dist u v := by
  unfold B E plus modulus
  simp only [dist_add_right, mul_assoc,add_mul]
  exact add_le_add (sample_dist k p _ _ _ _ _) (sample_dist k p _ _ _ _ _)
