/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAtomTrace
public import PlasmaLean.Design.CircularMovingShiftWork

/-! # Uniform derivatives of the translated surface mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Filter Topology


open Set Real MeasureTheory CoilControl CoilControl.SmoothBoundary
open scoped ContDiff


/-- Angular trace of the signed atom on the chosen interface. -/
def atomHeight (s : ℕ) (side : Bool) (k : Bool × FaceMode) :=
  synthesis s (if side then (atom s k.1 k.2).2 else (atom s k.1 k.2).1)

theorem atomHeight_continuous (s : ℕ) (side : Bool) (k : Bool × FaceMode) :
    Continuous (atomHeight s side k) := by
  change Continuous (fun q => atomHeight s side k q)
  have c := (faceWave_diff k.2).continuous
  have d := (Complex.continuous_re.comp c).sub (Complex.continuous_im.comp c)
  rcases k with ⟨b,k⟩
  cases b <;> cases side <;> unfold atomHeight <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,atom_fst,atom_snd] <;>
    first | exact continuous_const | exact d

theorem atomHeight_abs (s : ℕ) (side : Bool) (k : Bool × FaceMode) (q : Plane) :
    |atomHeight s side k q| ≤ 2 := by
  have b := abs_sub _ _ |>.trans (add_le_add
    (Complex.abs_re_le_norm (faceWave k.2 q)) (Complex.abs_im_le_norm (faceWave k.2 q)))
  rw [faceWave_norm,show (1:ℝ)+1 = 2 by norm_num] at b
  rcases k with ⟨c,k⟩
  cases c <;> cases side <;> unfold atomHeight <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,atom_fst,atom_snd] <;>
    first | exact b | norm_num

/-- Surface mass after the same angular translation of the two arguments. -/
def orbitMass (i : CurvedFace) (s : ℕ) (side : Bool) (e : Plane)
    (k l : Bool × FaceMode) (t : ℝ) :=
  weightedRow i (fun q => atomHeight s side k (q-t • e))
    (fun q => atomHeight s side l (q-t • e))

private def massJet (i : CurvedFace) (e : Plane) : ℕ → Plane → ℝ
  | 0 => i.area
  | n+1 => fun q => fderiv ℝ (massJet i e n) q e

variable (i : CurvedFace) (s : ℕ) (side : Bool) (e : Plane) (k l : Bool × FaceMode)

private theorem jet_smooth (n : ℕ) : ContDiff ℝ ∞ (massJet i e n) := by
  induction n with
  | zero => exact i.area_smooth
  | succ n ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem orbitMass_eq (t : ℝ) :
    orbitMass i s side e k l t =
      SmoothBoundary.cell (fun q => i.area (q+t • e) * atomHeight s side k q *
        atomHeight s side l q) := by
  let F := fun q => i.area q * atomHeight s side k (q-t • e) * atomHeight s side l (q-t • e)
  have p (j : Bool × FaceMode) : Periodic (atomHeight s side j) := synthesis_periodic _
  have cf : Continuous F :=
    (((jac_cont i.toClockFace).mul ((atomHeight_continuous s side k).comp
      (continuous_id.sub continuous_const))).mul
        ((atomHeight_continuous s side l).comp (continuous_id.sub continuous_const)))
  have pf : Periodic F := by
    have eq (d : Plane) (ax : ∀ q, i.area (q+d) = i.area q)
        (px : ∀ j q, atomHeight s side j (q+d) = atomHeight s side j q) (q : Plane) :
        F (q+d) = F q := by
      simp only [F,ax,show q+d-t • e = q-t • e+d by abel,px]
    constructor
    · intro x y
      simpa using eq (2*π,0) (fun ⟨a,b⟩ => by simpa using i.area_periodic.first a b)
        (fun j ⟨a,b⟩ => by simpa using (p j).first a b) (x,y)
    · intro x y
      simpa using eq (0,2*π) (fun ⟨a,b⟩ => by simpa using i.area_periodic.second a b)
        (fun j ⟨a,b⟩ => by simpa using (p j).second a b) (x,y)
  have a := AmbientShift.cell_shift pf (t • e)
  rw [cell_eq cf] at a
  simpa only [orbitMass,weightedRow,F,add_sub_cancel_right] using a.symm

private def movingMass (n : ℕ) (t : ℝ) :=
  SmoothBoundary.cell (fun q => massJet i e n (q+t • e) *
    atomHeight s side k q * atomHeight s side l q)

private theorem mass_rate (n : ℕ) (t : ℝ) :
    HasDerivAt (movingMass i s side e k l n) (movingMass i s side e k l (n+1) t) t := by
  let G := fun (m : ℕ) (v : ℝ) (q : Plane) =>
    massJet i e m (q+(t+v) • e) * atomHeight s side k q * atomHeight s side l q
  have c (m) : Continuous (Function.uncurry (G m)) := by
    have cg : Continuous (fun p : ℝ × Plane => p.2 + (t+p.1) • e) := by fun_prop
    exact (((jet_smooth i e m).continuous.comp cg).mul
      ((atomHeight_continuous s side k).comp continuous_snd)).mul
        ((atomHeight_continuous s side l).comp continuous_snd)
  have diff (v q) : HasDerivAt (fun z => G n z q) (G (n+1) v q) v := by
    have d : HasDerivAt (fun z : ℝ => q+(t+z) • e) e v := by
      simpa using ((((hasDerivAt_id' v).const_add t).smul_const e).const_add q)
    have h := ((jet_smooth i e n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v d
    exact (h.mul_const _).mul_const _
  have h := cell_deriv (f := G n) (g := G (n+1))
    (Eventually.of_forall fun v => (c n).comp
      (show Continuous (fun q : Plane => (v,q)) from continuous_const.prodMk continuous_id))
    (Eventually.of_forall diff) (Eventually.of_forall fun v q => (c _).continuousAt)
  have a : HasDerivAt (fun z => movingMass i s side e k l n (t+z))
      (movingMass i s side e k l (n+1) t) (t-t) := by
    simpa only [movingMass,G,add_zero,sub_self] using h
  simpa only [Function.comp_def,add_sub_cancel,mul_one] using
    a.comp (h := fun z => z-t) t ((hasDerivAt_id' t).sub_const t)

private theorem mass_nth (n : ℕ) :
    iteratedDeriv n (orbitMass i s side e k l) = movingMass i s side e k l n := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact funext (orbitMass_eq i s side e k l)
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (mass_rate i s side e k l n t).deriv

/-- Moving both signed atoms differentiates only the smooth area density. -/
theorem orbitMass_smooth : ContDiffAt ℝ ∞ (orbitMass i s side e k l) 0 := by
  have d (n : ℕ) : Differentiable ℝ (iteratedDeriv n (orbitMass i s side e k l)) := by
    rw [mass_nth]
    exact fun t => (mass_rate i s side e k l n t).differentiableAt
  exact (contDiff_iff_iteratedDeriv.mpr
    ⟨fun n _ => (d n).continuous, fun n _ => d n⟩).contDiffAt

/-- The bound has no frequency dependence before enlargement to the common
half-order energy weight. -/
theorem orbitMass_uniform (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l, |iteratedDeriv n (orbitMass i s side e k l) 0| ≤ C := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have c := (jet_smooth i e n).continuous
  obtain ⟨M,hm⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|M| * 2 * 2 * cellMeasure.real univ,by positivity,?_⟩
  intro k l
  rw [mass_nth,movingMass]
  simp only [zero_smul,add_zero]
  have cf := (c.mul (atomHeight_continuous s side k)).mul (atomHeight_continuous s side l)
  erw [cell_eq cf,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  have ev : ∀ᵐ q ∂cellMeasure, q ∈ angularCell := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
      (fun _ h => prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self h)
  filter_upwards [ev] with q hq
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul (mul_le_mul ((hm q hq).trans (le_abs_self _)) (atomHeight_abs s side k q)
    (norm_nonneg _) (abs_nonneg _)) (atomHeight_abs s side l q) (norm_nonneg _) (by positivity)

theorem orbitMass_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k l, |iteratedDeriv n (orbitMass i s side e k l) 0| ≤
      C * (Real.sqrt (R k.2 0) * Real.sqrt (R l.2 0)) := by
  obtain ⟨C,pc,h⟩ := orbitMass_uniform i s side e n
  refine ⟨C,pc,fun k l => (h k l).trans ?_⟩
  exact le_mul_of_one_le_right pc
    (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (one_le _ _))
      (Real.one_le_sqrt.mpr (one_le _ _)))

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
