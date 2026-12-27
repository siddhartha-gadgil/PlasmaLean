/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitCollar
public import PlasmaLean.Design.CircularMovingGraphCascade

/-! # The translated source at the fractional endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff

variable {q n : ℕ} {U K : Set Space} {F : Space → ℝ → Space} {f : ℝ → gradientSpace U}

private theorem projected_bound (hK : IsCompact K) (c : ∀ t, Continuous (fun z => F z t))
    (off : ∀ x, x ∉ K → ∀ t, F x t = 0)
    (rep : ∀ t, ∀ u : potentials, ⟪f t,testMap U u⟫ =
      ∫ x in U, ⟪F x t,gradient u.val x⟫) (k : ℕ) (h : ℝ) :
    ‖Δ_[h] ^[k] f 0‖^2 ≤ ∫ x in K, ‖Δ_[h] ^[k] (F x) 0‖^2 := by
  have mem (t : ℝ) : MemLp (fun x => F x t) 2 (volume.restrict U) :=
    (c t).memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by by_contra e; exact hx (off x e t)))
  let v (t : ℝ) := (mem t).toLp _
  have e : f = fun t => (gradientSpace U).orthogonalProjectionOnto (v t) := by
    funext t
    apply test_ext
    intro u
    rw [rep,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem t).coeFn_toLp,testVector_ae U u] with x hx hy
    rw [show v t x = F x t from hx,← hy]
    rfl
  have proj (m : ℕ) (t : ℝ) : Δ_[h] ^[m] f t =
      (gradientSpace U).orthogonalProjectionOnto (Δ_[h] ^[m] v t) := by
    induction m generalizing t with
    | zero => rw [e]; rfl
    | succ m ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]
  have ae (m : ℕ) (t : ℝ) :
      ∀ᵐ x ∂volume.restrict U, (Δ_[h] ^[m] v t) x = Δ_[h] ^[m] (F x) t := by
    induction m generalizing t with
    | zero => exact (mem t).coeFn_toLp
    | succ m ih =>
      simp only [Function.iterate_succ_apply',fwdDiff]
      filter_upwards [Lp.coeFn_sub (Δ_[h] ^[m] v (t+h)) (Δ_[h] ^[m] v t),
        ih (t+h),ih t] with x hx ha hb
      rw [hx,Pi.sub_apply,ha,hb]
  have outside (x) (hx : x ∉ K) : ‖Δ_[h] ^[k] (F x) 0‖^2 = 0 := by
    have z : F x = 0 := funext (off x hx)
    rw [z]
    have a (m : ℕ) : Δ_[h] ^[m] (0 : ℝ → Space) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',ih]; ext; simp [fwdDiff]
    simp [a]
  rw [proj]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((gradientSpace U).norm_orthogonalProjectionOnto_apply_le _) 2).trans ?_
  rw [lp_two_mass,setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  refine le_trans (b := ∫ x in U, ‖Δ_[h] ^[k] (F x) 0‖^2) ?_ ?_
  · exact le_of_eq (integral_congr_ae ((ae k 0).mono (fun x hx => congrArg (fun y : Space => ‖y‖^2) hx)))
  · apply setIntegral_le_integral _ (.of_forall fun _ => sq_nonneg _)
    apply Continuous.integrable_of_hasCompactSupport ((continuous_delta c _ _ _).norm.pow _)
    exact HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by by_contra y; exact hx (outside x y))

/-- Transferring the profile to the gradient-space Riesz representative
does not cost derivatives. -/
theorem load_profile (hK : IsCompact K) (c : DyProfile q n K F)
    (off : ∀ x, x ∉ K → ∀ t, F x t = 0)
    (rep : ∀ t, ∀ u : potentials, ⟪f t,testMap U u⟫ =
      ∫ x in U, ⟪F x t,gradient u.val x⟫) :
    (∀ k ≤ n, AtOrder k f) ∧ HalfOrbit n f := by
  have b := projected_bound hK c.cont off rep
  have d (k) (hk : k ≤ n+1) :
      DyCost n k K (fun j x => Δ_[dyStep j] ^[k] (F x) 0) := by
    simpa only [zero_smul] using c.cost k hk 0
  constructor
  · intro k hk
    obtain ⟨C,p,h⟩ := (d k (by omega)).low hk
    refine ⟨√C,by positivity,fun j => ?_⟩
    have u := dyStep_pos j
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt p]
    exact (b _ _).trans (h j)
  · apply ((d (n+1) le_rfl).top rfl).of_nonneg_of_le (fun _ => by positivity)
    exact fun j => mul_le_mul_of_nonneg_left (b _ _) (by positivity)

open scoped ShapeCoefficient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : AmbientShift) (D : X →ₗ[ℝ] (Space → Space)) {u : X}

private theorem graph_source_profile (hK : IsCompact K) (p : n ≤ 2*q) (l : q ≤ n)
    (cu : ContDiff ℝ (q+1) (D u)) (ku : HasCompactSupport (D u))
    (energy : Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
      motionEnergy (shiftedMotion P (D u) (n+1) j)))
    (inv : ∀ x, (jac D u x).IsInvertible) (pos : ∀ x, 0 < (jac D u x).det)
    {B : Space → Space} (cb : ContDiff ℝ (↑(n+1 : ℕ)) B) :
    DyProfile q n K (fun x t => P.piolaMatrix t x
      (B (P.move t x) - metric D u (P.move t x) (B (P.move t x)))) := by
  have r : DyProfile q n K (fun x t => P.piolaMatrix t x) :=
    DyProfile.smooth hK (fun t => P.piolaMatrix_smooth.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)) (fun _ _ =>
        ((P.piolaMatrix_smooth.of_le (by simp)).comp
          (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
  have c : Continuous (jac D u) :=
    (contDiff_id.add cu).continuous_fderiv (by simp)
  have m := (P.graphJac_profile D hK p cu ku energy).tensor hK p
    (c.comp (P.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)))
    (fun _ _ => inv _) (fun _ _ => pos _)
  have b : DyProfile q n K (fun x t => B (P.move t x)) := by
    have e : ContDiff ℝ (↑(n+1 : ℕ)) (fun z : Space × ℝ => B (P.move z.2 z.1)) :=
      cb.comp ((P.smooth.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst))
    have ca t : Continuous (fun z => B (P.move t z)) := cb.continuous.comp (P.regular t).continuous
    refine ⟨ca,fun _ _ => (e.of_le (by exact_mod_cast (show q ≤ n+1 by omega))).contDiffAt,
      fun k hk a => ?_⟩
    exact UniformStep.cost hK (fun j => continuous_delta (A := fun x t => B (P.move t x)) ca _ _ _)
      (uniform_delta (A := fun x t => B (P.move t x)) hK ca (fun _ _ =>
        (e.of_le (by exact_mod_cast hk)).contDiffAt) a)
  let L := (ContinuousLinearMap.apply ℝ (E' := Space) Space).flip
  have d : DyProfile q n K (fun x t => metric D u (P.move t x) (B (P.move t x))) :=
    m.bilinear hK p L b
  simp_rw [sub_eq_add_neg]
  exact r.bilinear hK p L (b.add hK (d.linear hK (-(ContinuousLinearMap.id ℝ Space))))

open Metric

private theorem spatial_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : ℕ} (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact (show ContDiff ℝ n χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]



variable {L Ω : Set Space} {B : Space → Space} {v : gradientSpace U}
  {A : ShapeCoefficient} {M : ℝ → ShapeCoefficient}

set_option maxHeartbeats 550000 in
/-- The weak correction automatically supplies the translated right-hand side
bounds, with one extra derivative on the reference field near the active region. -/
theorem graphLoad_rates (hL : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    (mu : MeasurableSet U) (side : ∀ t, P.move t '' U = U)
    (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω)
    (cb : ContDiffOn ℝ (↑(n+1 : ℕ)) B Ω)
    (p : n ≤ 2*q) (l : q ≤ n) (cu : ContDiff ℝ (q+1) (D u))
    (energy : Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
      motionEnergy (shiftedMotion P (D u) (n+1) j)))
    (inv : ∀ x, (jac D u x).IsInvertible) (pos : ∀ x, 0 < (jac D u x).det)
    (sol : WeakCorrection D U B u v)
    (ea : ∀ x, A x = metric D u x) (eq : ∀ t x, M t x = P.shiftMatrix A t x) :
    (∀ k ≤ n, AtOrder k (fun t => compress U M t (P.pullGradient U t v))) ∧
      HalfOrbit n (fun t => compress U M t (P.pullGradient U t v)) := by
  obtain ⟨Y,cY,_,eY⟩ := spatial_cut (hL.inter_left isClosed_closure) op sub cb
  obtain ⟨W,cW,hW⟩ := P.compact
  have ku : HasCompactSupport (D u) :=
    HasCompactSupport.of_support_subset_isCompact hL
      (fun x hx => by by_contra e; exact hx (fix u x e))
  have H := graph_source_profile P D (hL.union cW) p l cu ku energy inv pos cY
  apply load_profile (hL.union cW) H
  · intro x hx t
    obtain ⟨hl,hw⟩ := not_or.mp hx
    simp [hW t x hw,metric_off D hL fix u x hl]
  intro t b
  have he : ∀ w : potentials, ⟪matrix U A v,testMap U w⟫ =
      ∫ x in U, ⟪Y x - metric D u x (Y x),gradient w.val x⟫ := by
    intro w
    change ⟪compress U (fun _ : X => A) u v,testMap U w⟫ = _
    rw [compress_pair D U (A := fun _ : X => A) ea,sol]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem mu,testVector_ae U w] with x hx hw
    change ⟪B x - metric D u x (B x),(testVector U w).val x⟫ = _
    rw [hw]
    by_cases h : x ∈ L
    · simp only [(eY x ⟨subset_closure hx,h⟩).self_of_nhds]
    simp [metric_off D hL fix u x h]
  rw [← translated_matrix (P := P) mu side eq,P.translated_equation mu side rfl,
    translatedLoad,ContinuousLinearMap.adjoint_inner_left,P.pullGradient_test mu side,he,
    P.piola_test mu side]
