/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PlanarOrbit
public import PlasmaLean.Theory.Fields.QSParallel
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Theory.Fields.ExteriorLine
public import PlasmaLean.Theory.Fields.RegularTorus
public import TauCeti.Analysis.Green.Winding
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# No regular compact level of the potential inside a wall region (paper, Corollary [wall])

See the docstring of `VacuumField.not_wall_of_poleTest` for the statement.
-/

open scoped RealInnerProductSpace
open InnerProductSpace Set Metric Filter Topology Complex MeasureTheory

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Wall

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank

/-! ## Vector algebra -/

theorem cross_cross_bac (a b c : Space) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext i
  fin_cases i <;> simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem cross_anticomm_w (a b : Space) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross, crossProduct] <;> ring

theorem cross_self_w (a : Space) : cross a a = 0 := by
  ext i
  fin_cases i <;> simp [cross, crossProduct] <;> ring

theorem inner_self_cross_w (a b : Space) : ⟪a, cross a b⟫ = 0 := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_cross_self_w (a b : Space) : ⟪b, cross a b⟫ = 0 := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cross_add_r' (a b c : Space) : cross a (b + c) = cross a b + cross a c := by
  ext i
  fin_cases i <;> simp [cross, crossProduct] <;> ring

theorem cross_smul_r' (r : ℝ) (a b : Space) : cross a (r • b) = r • cross a b := by
  ext i
  fin_cases i <;> simp [cross, crossProduct]

theorem exists_cross_ne {u : Space} (hu : u ≠ 0) : ∃ v, cross u v ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h (EuclideanSpace.single 0 1)
  have h1 := h (EuclideanSpace.single 1 1)
  have a1 := congrArg (fun w : Space => w 1) h0
  have a2 := congrArg (fun w : Space => w 2) h0
  have b0 := congrArg (fun w : Space => w 2) h1
  simp [cross, crossProduct] at a1 a2 b0
  apply hu
  ext i
  fin_cases i <;> simp [*]

/-! ## Orthonormal frames -/

/-- An orthonormal frame `(e₁, e₂, u)` with `e₂ = u × e₁`. -/
structure Frame where
  u : Space
  e1 : Space
  norm_u : ‖u‖ = 1
  norm_e1 : ‖e1‖ = 1
  orth : ⟪u, e1⟫ = 0

namespace Frame

variable (F : Frame)

/-- `e₂ = u × e₁`. -/
def e2 : Space := cross F.u F.e1

theorem uu : ⟪F.u, F.u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_u]; norm_num
theorem e1e1 : ⟪F.e1, F.e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.norm_e1]; norm_num
theorem ue1' : ⟪F.u, F.e1⟫ = 0 := F.orth
theorem e1u : ⟪F.e1, F.u⟫ = 0 := by rw [real_inner_comm]; exact F.orth
theorem ue2 : ⟪F.u, F.e2⟫ = 0 := inner_self_cross_w _ _
theorem e2u : ⟪F.e2, F.u⟫ = 0 := by rw [real_inner_comm]; exact F.ue2
theorem e1e2 : ⟪F.e1, F.e2⟫ = 0 := inner_cross_self_w _ _
theorem e2e1 : ⟪F.e2, F.e1⟫ = 0 := by rw [real_inner_comm]; exact F.e1e2
theorem e2e2 : ⟪F.e2, F.e2⟫ = 1 := by
  rw [e2, inner_cross_cross_lagrange, F.uu, F.e1e1, F.orth, F.e1u]; ring
theorem u_cross_e1 : cross F.u F.e1 = F.e2 := rfl
theorem u_cross_e2 : cross F.u F.e2 = -F.e1 := by
  rw [e2, cross_cross_bac, F.orth, F.uu]; simp
theorem u_cross_u : cross F.u F.u = 0 := cross_self_w _
theorem e2_cross_u : cross F.e2 F.u = F.e1 := by
  rw [cross_anticomm_w, u_cross_e2, neg_neg]
theorem e1_cross_e2 : cross F.e1 F.e2 = F.u := by
  rw [e2, cross_cross_bac, F.e1e1, F.e1u]; simp

/-- Every vector is the sum of its components along the frame. -/
theorem decomp (v : Space) : v = ⟪v, F.e1⟫ • F.e1 + ⟪v, F.e2⟫ • F.e2 + ⟪v, F.u⟫ • F.u := by
  have h := tripleDet_smul F.e1 F.e2 F.u v
  have hdet : tripleDet F.e1 F.e2 F.u = 1 := by rw [tripleDet, e2_cross_u, e1e1]
  rw [hdet, one_smul, e2_cross_u, F.u_cross_e1, e1_cross_e2] at h
  exact h

/-- Parseval's identity for the frame. -/
theorem norm_sq_eq (v : Space) : ‖v‖ ^ 2 = ⟪v, F.e1⟫ ^ 2 + ⟪v, F.e2⟫ ^ 2 + ⟪v, F.u⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 2 [F.decomp v]
  simp only [inner_add_right, inner_smul_right]
  ring

end Frame

theorem exists_frame {a : Space} (ha : a ≠ 0) : ∃ F : Frame, a = ‖a‖ • F.u := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u := ‖a‖⁻¹ • a with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hun; exact zero_ne_one hun
  obtain ⟨v, hv⟩ := exists_cross_ne hu0
  set w := cross u v
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hv
  refine ⟨⟨u, ‖w‖⁻¹ • w, hun, ?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
  · rw [inner_smul_right, inner_self_cross_w, mul_zero]
  · change a = ‖a‖ • (‖a‖⁻¹ • a)
    rw [smul_smul, mul_inv_cancel₀ hna.ne', one_smul]

/-! ## The meridional slice -/

namespace Frame

variable (F : Frame) (c : Space)

/-- The meridional half-plane through `c`: `ι(w) = c + Re w e₁ + Im w u`. -/
def iota (w : ℂ) : Space := c + w.re • F.e1 + w.im • F.u

/-- The circle about the axis `c + ℝ u` through `ι(w)`. -/
def circ (w : ℂ) (θ : ℝ) : Space :=
  c + (w.re * Real.cos θ) • F.e1 + (w.re * Real.sin θ) • F.e2 + w.im • F.u

/-- Cylindrical coordinates `(R, z)` about the axis `c + ℝ u`, as a complex number. -/
def proj (x : Space) : ℂ :=
  ⟨√(⟪x - c, F.e1⟫ ^ 2 + ⟪x - c, F.e2⟫ ^ 2), ⟪x - c, F.u⟫⟩

/-- The linear part of `ι`. -/
def iotaL : ℂ →L[ℝ] Space := Complex.reCLM.smulRight F.e1 + Complex.imCLM.smulRight F.u

theorem iotaL_apply (w : ℂ) : F.iotaL w = w.re • F.e1 + w.im • F.u := by
  simp [iotaL]

theorem iota_eq (w : ℂ) : F.iota c w = c + F.iotaL w := by
  rw [iota, iotaL_apply, add_assoc]

theorem hasFDerivAt_iota (w : ℂ) : HasFDerivAt (F.iota c) F.iotaL w := by
  have : F.iota c = fun w => c + F.iotaL w := funext (F.iota_eq c)
  rw [this]
  exact F.iotaL.hasFDerivAt.const_add c

theorem continuous_iota : Continuous (F.iota c) := by unfold iota; fun_prop

theorem continuous_circ : Continuous fun p : ℂ × ℝ => F.circ c p.1 p.2 := by
  unfold circ; fun_prop

theorem continuous_proj : Continuous (F.proj c) := by
  have h : F.proj c = fun x => ((√(⟪x - c, F.e1⟫ ^ 2 + ⟪x - c, F.e2⟫ ^ 2) : ℝ) : ℂ) +
      ((⟪x - c, F.u⟫ : ℝ) : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [proj]
  rw [h]
  fun_prop

theorem circ_sub (w : ℂ) (θ : ℝ) : F.circ c w θ - c =
    (w.re * Real.cos θ) • F.e1 + (w.re * Real.sin θ) • F.e2 + w.im • F.u := by
  simp only [circ]; abel

theorem inner_circ_e1 (w : ℂ) (θ : ℝ) : ⟪F.circ c w θ - c, F.e1⟫ = w.re * Real.cos θ := by
  rw [circ_sub]
  simp only [inner_add_left, real_inner_smul_left, F.e1e1, F.e2e1, F.ue1']
  ring

theorem inner_circ_e2 (w : ℂ) (θ : ℝ) : ⟪F.circ c w θ - c, F.e2⟫ = w.re * Real.sin θ := by
  rw [circ_sub]
  simp only [inner_add_left, real_inner_smul_left, F.e1e2, F.e2e2, F.ue2]
  ring

theorem inner_circ_u (w : ℂ) (θ : ℝ) : ⟪F.circ c w θ - c, F.u⟫ = w.im := by
  rw [circ_sub]
  simp only [inner_add_left, real_inner_smul_left, F.e1u, F.e2u, F.uu]
  ring

theorem circ_zero (w : ℂ) : F.circ c w 0 = F.iota c w := by
  simp [circ, iota]

theorem proj_circ {w : ℂ} (hw : 0 ≤ w.re) (θ : ℝ) : F.proj c (F.circ c w θ) = w := by
  apply Complex.ext
  · simp only [proj, inner_circ_e1, inner_circ_e2]
    rw [show (w.re * Real.cos θ) ^ 2 + (w.re * Real.sin θ) ^ 2 = w.re ^ 2 by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]]
    exact Real.sqrt_sq hw
  · simp only [proj, inner_circ_u]

theorem proj_iota {w : ℂ} (hw : 0 ≤ w.re) : F.proj c (F.iota c w) = w := by
  rw [← F.circ_zero, F.proj_circ c hw]

theorem proj_re_nonneg (x : Space) : 0 ≤ (F.proj c x).re := Real.sqrt_nonneg _

theorem exists_angle (x : Space) : ∃ θ, F.circ c (F.proj c x) θ = x := by
  set z : ℂ := ⟨⟪x - c, F.e1⟫, ⟪x - c, F.e2⟫⟩
  have hz : ‖z‖ = (F.proj c x).re := by
    simp only [proj, Complex.norm_def, Complex.normSq_mk, z]
    congr 1; ring
  refine ⟨Complex.arg z, ?_⟩
  have h1 : (F.proj c x).re * Real.cos (Complex.arg z) = ⟪x - c, F.e1⟫ := by
    rw [← hz, Complex.norm_mul_cos_arg]
  have h2 : (F.proj c x).re * Real.sin (Complex.arg z) = ⟪x - c, F.e2⟫ := by
    rw [← hz, Complex.norm_mul_sin_arg]
  have h3 : (F.proj c x).im = ⟪x - c, F.u⟫ := rfl
  rw [circ, h1, h2, h3, add_assoc, add_assoc, ← add_assoc (⟪x - c, F.e1⟫ • F.e1),
    ← F.decomp (x - c)]
  abel

theorem norm_proj (x : Space) : ‖F.proj c x‖ = ‖x - c‖ := by
  have h : ‖F.proj c x‖ ^ 2 = ‖x - c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, F.norm_sq_eq (x - c)]
    simp only [proj]
    rw [← sq, ← sq, Real.sq_sqrt (by positivity)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem cross_u_circ (w : ℂ) (θ : ℝ) :
    cross F.u (F.circ c w θ - c) = w.re • (Real.cos θ • F.e2 - Real.sin θ • F.e1) := by
  rw [circ_sub]
  simp only [cross_add_r', cross_smul_r' _ F.u, F.u_cross_e1, F.u_cross_e2, F.u_cross_u]
  rw [smul_sub, smul_smul, smul_smul, smul_neg, smul_zero, add_zero]
  module

theorem hasDerivAt_circ (w : ℂ) (θ : ℝ) :
    HasDerivAt (F.circ c w) (w.re • (Real.cos θ • F.e2 - Real.sin θ • F.e1)) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).const_mul w.re).smul_const F.e1
  have h2 := ((Real.hasDerivAt_sin θ).const_mul w.re).smul_const F.e2
  have := ((h1.const_add c).add h2).add_const (w.im • F.u)
  convert this using 1
  · funext θ'; simp [circ]
  · rw [smul_sub, smul_smul, smul_smul]
    module

/-- A point with `R = 0` lies on the axis: `u × (x − c) = 0`. -/
theorem cross_u_eq_zero_of_re {x : Space} (h : (F.proj c x).re = 0) :
    cross F.u (x - c) = 0 := by
  have hs : ⟪x - c, F.e1⟫ ^ 2 + ⟪x - c, F.e2⟫ ^ 2 = 0 := by
    have h' : √(⟪x - c, F.e1⟫ ^ 2 + ⟪x - c, F.e2⟫ ^ 2) = 0 := h
    rwa [Real.sqrt_eq_zero (by positivity)] at h'
  have h1 : ⟪x - c, F.e1⟫ = 0 := by nlinarith [sq_nonneg ⟪x - c, F.e1⟫, sq_nonneg ⟪x - c, F.e2⟫]
  have h2 : ⟪x - c, F.e2⟫ = 0 := by nlinarith [sq_nonneg ⟪x - c, F.e1⟫, sq_nonneg ⟪x - c, F.e2⟫]
  rw [F.decomp (x - c), h1, h2, zero_smul, zero_smul, zero_add, zero_add, cross_smul_r',
    F.u_cross_u, smul_zero]

end Frame

theorem iota_sub (F : Frame) (c : Space) (w : ℂ) : F.iota c w - c = w.re • F.e1 + w.im • F.u := by
  simp only [Frame.iota]; abel

theorem norm_iota_sub (F : Frame) (c : Space) (w : ℂ) : ‖F.iota c w - c‖ = ‖w‖ := by
  have h : ‖F.iota c w - c‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [F.norm_sq_eq, iota_sub, Complex.sq_norm, Complex.normSq_apply]
    simp only [inner_add_left, real_inner_smul_left, F.e1e1, F.ue1', F.e1u, F.e1e2, F.ue2,
      F.uu]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem cross_u_iota (F : Frame) (c : Space) (w : ℂ) :
    cross F.u (F.iota c w - c) = w.re • F.e2 := by
  rw [← F.circ_zero, F.cross_u_circ]
  simp

/-! ## The geometric core -/

/-- The data of the geometric core of the argument. `S₀` is a compact piece of the level
`{ψ = c₀}` in `Ω`, maximal among connected subsets of the level that meet it; `ψ` and `B` are
symmetric about the axis `c + ℝ u` near `S₀` (`⟪u × (x − c), ∇ψ⟫ = 0`, `⟪u × (x − c), B⟫ = 0`),
`B` is tangent to the levels of `ψ`, and on `S₀` the axis is avoided and `B`, `∇ψ` are
nonzero. -/
structure Core (F : Frame) (c : Space) (D Ω T S₀ : Set Space) (B : Space → Space)
    (ψ : Space → ℝ) (c₀ : ℝ) : Prop where
  vacuum : VacuumField D B
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  compl_conn : IsPreconnected Ωᶜ
  sub_D : Ω ⊆ D
  compact : IsCompact S₀
  nonempty : S₀.Nonempty
  level : ∀ y ∈ S₀, y ∈ Ω ∧ ψ y = c₀
  maximal : ∀ s : Set Space, IsPreconnected s → s ⊆ {x | x ∈ Ω ∧ ψ x = c₀} →
    (s ∩ S₀).Nonempty → s ⊆ S₀
  isOpen_T : IsOpen T
  sub_T : S₀ ⊆ T
  T_sub : T ⊆ Ω
  smooth_psi : ContDiffOn ℝ 2 ψ Ω
  sym_psi : ∀ x ∈ T, ⟪cross F.u (x - c), gradient ψ x⟫ = 0
  sym_B : ∀ x ∈ D, ⟪cross F.u (x - c), B x⟫ = 0
  tangent : ∀ x ∈ Ω, ⟪gradient ψ x, B x⟫ = 0
  off_axis : ∀ x ∈ S₀, cross F.u (x - c) ≠ 0
  B_ne : ∀ x ∈ S₀, B x ≠ 0
  grad_ne : ∀ x ∈ S₀, gradient ψ x ≠ 0

namespace Core

variable {F : Frame} {c : Space} {D Ω T S₀ : Set Space} {B : Space → Space} {ψ : Space → ℝ}
  {c₀ : ℝ} (H : Core F c D Ω T S₀ B ψ c₀)
include H

theorem psi_diff {x : Space} (hx : x ∈ Ω) : DifferentiableAt ℝ ψ x :=
  (H.smooth_psi.contDiffAt (H.isOpen.mem_nhds hx)).differentiableAt (by norm_num)

theorem re_pos {x : Space} (hx : x ∈ S₀) : 0 < (F.proj c x).re := by
  rcases (F.proj_re_nonneg c x).lt_or_eq with h | h
  · exact h
  · exact absurd (F.cross_u_eq_zero_of_re c h.symm) (H.off_axis x hx)

/-- **`S₀` is a surface of revolution**: the circle about the axis through a point of `S₀` lies
in `S₀`. -/
theorem circ_mem {x : Space} (hx : x ∈ S₀) (θ : ℝ) : F.circ c (F.proj c x) θ ∈ S₀ := by
  set w := F.proj c x
  have hw : 0 ≤ w.re := (H.re_pos hx).le
  set A := {θ : ℝ | F.circ c w θ ∈ S₀}
  have hcont : Continuous (F.circ c w) := by unfold Frame.circ; fun_prop
  have hclosed : IsClosed A := H.compact.isClosed.preimage hcont
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro θ₁ hθ₁
    have hT : F.circ c w θ₁ ∈ T := H.sub_T hθ₁
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((H.isOpen_T).preimage hcont) θ₁ hT
    have hsub : Icc (θ₁ - ε / 2) (θ₁ + ε / 2) ⊆ F.circ c w ⁻¹' T := fun θ hθ =>
      hball (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
    -- `ψ` is constant along the arc
    have hderiv : ∀ θ ∈ Icc (θ₁ - ε / 2) (θ₁ + ε / 2),
        HasDerivAt (fun θ => ψ (F.circ c w θ)) 0 θ := by
      intro θ hθ
      have hTθ := hsub hθ
      have h1 := (H.psi_diff (H.T_sub hTθ)).hasFDerivAt.comp_hasDerivAt θ
        (F.hasDerivAt_circ c w θ)
      have h0 : fderiv ℝ ψ (F.circ c w θ) (w.re • (Real.cos θ • F.e2 - Real.sin θ • F.e1)) = 0 := by
        rw [← F.cross_u_circ, ← inner_gradient_left, real_inner_comm]
        exact H.sym_psi _ hTθ
      rw [h0] at h1
      exact h1
    have hconst : ∀ θ ∈ Icc (θ₁ - ε / 2) (θ₁ + ε / 2),
        ψ (F.circ c w θ) = ψ (F.circ c w (θ₁ - ε / 2)) :=
      constant_of_has_deriv_right_zero
        (fun θ hθ => (hderiv θ hθ).continuousAt.continuousWithinAt)
        (fun θ hθ => (hderiv θ ⟨hθ.1, hθ.2.le⟩).hasDerivWithinAt)
    have harc : F.circ c w '' Icc (θ₁ - ε / 2) (θ₁ + ε / 2) ⊆ S₀ := by
      refine H.maximal _ (isPreconnected_Icc.image _ hcont.continuousOn) ?_ ?_
      · rintro _ ⟨θ, hθ, rfl⟩
        refine ⟨H.T_sub (hsub hθ), ?_⟩
        have hθ₁m : θ₁ ∈ Icc (θ₁ - ε / 2) (θ₁ + ε / 2) := ⟨by linarith, by linarith⟩
        rw [hconst θ hθ, ← hconst θ₁ hθ₁m]
        exact (H.level _ hθ₁).2
      · exact ⟨F.circ c w θ₁, ⟨θ₁, ⟨by linarith, by linarith⟩, rfl⟩, hθ₁⟩
    exact Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith))
      fun θ hθ => harc ⟨θ, hθ, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ := F.exists_angle c x
  have hA : A = univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
    (Set.ne_empty_iff_nonempty.mpr ⟨θ₀, by
      change F.circ c w θ₀ ∈ S₀
      rw [hθ₀]; exact hx⟩)
  have hθ : θ ∈ A := hA ▸ mem_univ θ
  exact hθ

/-- The meridional section of `S₀`. -/
def Cs (F : Frame) (c : Space) (S₀ : Set Space) : Set ℂ := {w | F.iota c w ∈ S₀ ∧ 0 ≤ w.re}

omit H in
theorem mem_Cs {F : Frame} {c : Space} {S₀ : Set Space} {w : ℂ} :
    w ∈ Cs F c S₀ ↔ F.iota c w ∈ S₀ ∧ 0 ≤ w.re := Iff.rfl

theorem re_pos_Cs {w : ℂ} (hw : w ∈ Cs F c S₀) : 0 < w.re := by
  have := H.re_pos hw.1
  rwa [F.proj_iota c hw.2] at this

theorem isCompact_Cs : IsCompact (Cs F c S₀) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (H.compact.isClosed.preimage (F.continuous_iota c)).inter
      (isClosed_le continuous_const Complex.continuous_re)
  · obtain ⟨R, hR⟩ := H.compact.isBounded.subset_closedBall c
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw => ?_
    have := hR hw.1
    rw [mem_closedBall, dist_eq_norm, norm_iota_sub] at this
    rwa [mem_closedBall, dist_zero_right]

theorem Cs_nonempty : (Cs F c S₀).Nonempty := by
  obtain ⟨x, hx⟩ := H.nonempty
  refine ⟨F.proj c x, ?_, F.proj_re_nonneg c x⟩
  rw [← F.circ_zero]
  exact H.circ_mem hx 0

end Core

/-! ## The meridional field -/

/-- The meridional components `(⟪X, e1⟫, ⟪X, u⟫)` of a vector field on the half-plane
`ι(ℂ)`. -/
def mer (F : Frame) (c : Space) (X : Space → Space) (w : ℂ) : ℂ :=
  ⟨⟪X (F.iota c w), F.e1⟫, ⟪X (F.iota c w), F.u⟫⟩

theorem inner_iotaL (F : Frame) (a b : ℂ) :
    ⟪F.iotaL a, F.iotaL b⟫ = a.re * b.re + a.im * b.im := by
  simp only [F.iotaL_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, F.e1e1, F.ue1', F.e1u, F.uu]
  ring

theorem iotaL_one (F : Frame) : F.iotaL 1 = F.e1 := by simp [F.iotaL_apply]

theorem iotaL_I (F : Frame) : F.iotaL I = F.u := by simp [F.iotaL_apply]

theorem eq_iotaL_mer (F : Frame) (c : Space) (X : Space → Space) {w : ℂ}
    (h : ⟪X (F.iota c w), F.e2⟫ = 0) : X (F.iota c w) = F.iotaL (mer F c X w) := by
  rw [F.iotaL_apply]
  conv_lhs => rw [F.decomp (X (F.iota c w))]
  rw [h, zero_smul, add_zero]
  rfl

theorem inner_e2_eq_zero (F : Frame) (c : Space) {w : ℂ} (hw : 0 < w.re) {v : Space}
    (h : ⟪cross F.u (F.iota c w - c), v⟫ = 0) : ⟪v, F.e2⟫ = 0 := by
  rw [cross_u_iota, real_inner_smul_left, real_inner_comm] at h
  exact (mul_eq_zero.mp h).resolve_left hw.ne'

/-- A preconnected unbounded set missing the trace of a closed curve lies where the winding
number vanishes. -/
theorem windingNumber_eq_zero_of_unbounded {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hcl : γ a = γ b) {E : Set ℂ}
    (hE : IsPreconnected E) (hEu : ¬Bornology.IsBounded E) (hdisj : Disjoint E (γ '' uIcc a b))
    {z : ℂ} (hz : z ∈ E) : TauCeti.Contour.windingNumber γ a b z = 0 :=
  hγ.windingNumber_eq_zero_of_unbounded_component hcl fun hb =>
    hEu (hb.subset (hE.subset_connectedComponentIn hz hdisj.subset_compl_right))

theorem circ_periodic (F : Frame) (c : Space) (w : ℂ) :
    Function.Periodic (F.circ c w) (2 * Real.pi) := fun θ => by
  simp only [Frame.circ, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The swept region: points of the half-plane whose circle about the axis lies in `Ω`. -/
def Swept (F : Frame) (c : Space) (Ω : Set Space) : Set ℂ :=
  {w | 0 < w.re ∧ ∀ θ, F.circ c w θ ∈ Ω}

theorem isOpen_swept (F : Frame) (c : Space) {Ω : Set Space} (hΩ : IsOpen Ω) :
    IsOpen (Swept F c Ω) := by
  rw [isOpen_iff_mem_nhds]
  intro w₀ hw₀
  have hK : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ᶠ z : ℂ × ℝ in 𝓝 (w₀, θ), F.circ c z.1 z.2 ∈ Ω :=
    fun θ _ => (F.continuous_circ c).continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hw₀.2 θ))
  have h1 := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun w θ => F.circ c w θ ∈ Ω) hK
  have h2 : ∀ᶠ w in 𝓝 w₀, 0 < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw₀.1)
  filter_upwards [h1, h2] with w hw hre
  refine ⟨hre, fun θ => ?_⟩
  obtain ⟨θ', hθ', heq⟩ := (circ_periodic F c w).exists_mem_Ico₀ (by positivity) θ
  rw [heq]
  exact hw θ' (Ico_subset_Icc_self hθ')

namespace Core

variable {F : Frame} {c : Space} {D Ω T S₀ : Set Space} {B : Space → Space} {ψ : Space → ℝ}
  {c₀ : ℝ} (H : Core F c D Ω T S₀ B ψ c₀)
include H

theorem B_eq {w : ℂ} (hw : 0 < w.re) (hD : F.iota c w ∈ D) :
    B (F.iota c w) = F.iotaL (mer F c B w) :=
  eq_iotaL_mer F c B (inner_e2_eq_zero F c hw (H.sym_B _ hD))

theorem grad_eq {w : ℂ} (hw : 0 < w.re) (hT : F.iota c w ∈ T) :
    gradient ψ (F.iota c w) = F.iotaL (mer F c (gradient ψ) w) :=
  eq_iotaL_mer F c _ (inner_e2_eq_zero F c hw (H.sym_psi _ hT))

theorem mer_ne {w : ℂ} (hw : w ∈ Cs F c S₀) : mer F c B w ≠ 0 := fun h => by
  apply H.B_ne _ hw.1
  rw [H.B_eq (H.re_pos_Cs hw) (H.sub_D (H.T_sub (H.sub_T hw.1))), h, map_zero]

theorem mer_grad_ne {w : ℂ} (hw : w ∈ Cs F c S₀) : mer F c (gradient ψ) w ≠ 0 := fun h => by
  apply H.grad_ne _ hw.1
  rw [H.grad_eq (H.re_pos_Cs hw) (H.sub_T hw.1), h, map_zero]

theorem B_diff {x : Space} (hx : x ∈ D) : DifferentiableAt ℝ B x :=
  (H.vacuum.contDiffOn.contDiffAt (H.vacuum.isOpen.mem_nhds hx)).differentiableAt (by norm_num)

/-- **Transversality**: `ψ ∘ ι` has nonzero derivative across the meridional field on `Cs`. -/
theorem transverse {w : ℂ} (hw : w ∈ Cs F c S₀) :
    ∃ F' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => ψ (F.iota c w) - c₀) F' w ∧
      F' (I * mer F c B w) ≠ 0 := by
  have hT := H.sub_T hw.1
  have hre := H.re_pos_Cs hw
  refine ⟨(fderiv ℝ ψ (F.iota c w)).comp F.iotaL,
    ((H.psi_diff (H.T_sub hT)).hasFDerivAt.comp w (F.hasFDerivAt_iota c w)).sub_const c₀, ?_⟩
  set G := mer F c (gradient ψ) w
  set V := mer F c B w
  have htan : G.re * V.re + G.im * V.im = 0 := by
    have := H.tangent _ (H.T_sub hT)
    rwa [H.grad_eq hre hT, H.B_eq hre (H.sub_D (H.T_sub hT)), inner_iotaL] at this
  rw [ContinuousLinearMap.comp_apply, ← inner_gradient_left, H.grad_eq hre hT, inner_iotaL]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  intro h
  have hprod : (G.re ^ 2 + G.im ^ 2) * (V.re ^ 2 + V.im ^ 2) = 0 := by
    linear_combination (G.re * V.re + G.im * V.im) * htan + (G.im * V.re - G.re * V.im) * h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · apply H.mer_grad_ne hw
    exact Complex.ext (by simp only [Complex.zero_re]; nlinarith [sq_nonneg G.re, sq_nonneg G.im])
      (by simp only [Complex.zero_im]; nlinarith [sq_nonneg G.re, sq_nonneg G.im])
  · apply H.mer_ne hw
    exact Complex.ext (by simp only [Complex.zero_re]; nlinarith [sq_nonneg V.re, sq_nonneg V.im])
      (by simp only [Complex.zero_im]; nlinarith [sq_nonneg V.re, sq_nonneg V.im])

/-- The region where the meridional field is smooth and the axis is avoided. -/
def Wo (F : Frame) (c : Space) (T : Set Space) : Set ℂ := {w | 0 < w.re ∧ F.iota c w ∈ T}

theorem isOpen_Wo : IsOpen (Wo F c T) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (H.isOpen_T.preimage (F.continuous_iota c))

theorem contDiffOn_inner_B (v : Space) {U : Set ℂ} (hU : ∀ w ∈ U, F.iota c w ∈ D) :
    ContDiffOn ℝ 1 (fun w => ⟪v, B (F.iota c w)⟫) U := by
  have hι : ContDiff ℝ 1 (F.iota c) := by
    rw [show F.iota c = fun w => c + F.iotaL w from funext (F.iota_eq c)]
    exact contDiff_const.add F.iotaL.contDiff
  exact (innerSL ℝ v).contDiff.comp_contDiffOn
    ((H.vacuum.contDiffOn.of_le (by norm_num)).comp hι.contDiffOn hU)

theorem contDiffOn_mer : ContDiffOn ℝ 1 (mer F c B) (Wo F c T) := by
  have hU : ∀ w ∈ Wo F c T, F.iota c w ∈ D := fun w hw => H.sub_D (H.T_sub hw.2)
  have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn (H.contDiffOn_inner_B F.e1 hU)
  have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn (H.contDiffOn_inner_B F.u hU)
  refine (h1.add (h2.mul (contDiffOn_const (c := I)))).congr fun w _ => ?_
  apply Complex.ext <;> simp [mer, real_inner_comm]

/-- **The cut-off meridional field.** -/
theorem exists_cutoff : ∃ δ > 0, ∃ V : ℂ → ℂ, ContDiff ℝ 1 V ∧ HasCompactSupport V ∧
    (∀ w ∈ thickening δ (Cs F c S₀), V w = mer F c B w) ∧
    thickening δ (Cs F c S₀) ⊆ Wo F c T := by
  have hCW : Cs F c S₀ ⊆ Wo F c T := fun w hw => ⟨H.re_pos_Cs hw, H.sub_T hw.1⟩
  obtain ⟨δ', hδ', hsub⟩ := H.isCompact_Cs.exists_cthickening_subset_open H.isOpen_Wo hCW
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := δ') (E := Cs F c S₀))
    (isClosed_cthickening (δ := δ' / 2) (E := Cs F c S₀))
    (cthickening_subset_thickening' hδ' (by linarith) _)
  have htsupp : tsupport χ ⊆ cthickening δ' (Cs F c S₀) := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  have hχc : HasCompactSupport χ :=
    (H.isCompact_Cs.cthickening).of_isClosed_subset (isClosed_tsupport _) htsupp
  have hthick : thickening (δ' / 2) (Cs F c S₀) ⊆ Wo F c T :=
    ((thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)).trans hsub
  refine ⟨δ' / 2, by positivity, χ • mer F c B, ?_, hχc.smul_right, fun w hw => ?_, hthick⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ Wo F c T
    · exact hχ.contDiffAt.smul (H.contDiffOn_mer.contDiffAt (H.isOpen_Wo.mem_nhds hw))
    · have hnot : w ∉ tsupport χ := fun h => hw (hsub (htsupp h))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
      simp [hz]
  · have : χ w = 1 := (hone w).mp (thickening_subset_cthickening _ _ hw)
    simp [this]

/-- **Invariance**: an integral curve of the cut-off field starting in `Cs` stays in `Cs`. -/
theorem invariant {δ : ℝ} (hδ : 0 < δ) {V : ℂ → ℂ}
    (hV : ∀ w ∈ thickening δ (Cs F c S₀), V w = mer F c B w)
    (hsub : thickening δ (Cs F c S₀) ⊆ Wo F c T)
    (L : ℝ) (γ : ℝ → ℂ) (h0 : γ 0 ∈ Cs F c S₀)
    (hγ : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ (V (γ t)) (Icc 0 L) t) :
    ∀ t ∈ Icc 0 L, γ t ∈ Cs F c S₀ := by
  have hcont : ContinuousOn γ (Icc 0 L) := fun t ht => (hγ t ht).continuousWithinAt
  have hcl : IsClosed ({t | γ t ∈ Cs F c S₀} ∩ Icc 0 L) := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc H.isCompact_Cs.isClosed
    rwa [inter_comm] at this
  have key := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl h0 ?_
  · exact fun t ht => key ht
  rintro t ⟨ht, htI⟩
  have hmem : γ t ∈ thickening δ (Cs F c S₀) := self_subset_thickening hδ _ ht
  have hev : γ ⁻¹' thickening δ (Cs F c S₀) ∈ 𝓝[Icc 0 L] t :=
    hcont t (Ico_subset_Icc_self htI) (isOpen_thickening.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set b := min (t + ε / 2) L
  have htb : t < b := lt_min (by linarith) htI.2
  have hIcc : Icc t b ⊆ Icc 0 L := Icc_subset_Icc htI.1 (min_le_right _ _)
  have hth : ∀ τ ∈ Icc t b, γ τ ∈ thickening δ (Cs F c S₀) := fun τ hτ => by
    refine hball ⟨?_, hIcc hτ⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2, min_le_left (t + ε / 2) L]
  have hderiv : ∀ τ ∈ Ico t b,
      HasDerivWithinAt (fun τ => ψ (F.iota c (γ τ))) 0 (Ici τ) τ := by
    intro τ hτ
    have hτI : τ ∈ Icc 0 L := hIcc (Ico_subset_Icc_self hτ)
    have hthτ := hth τ (Ico_subset_Icc_self hτ)
    have hW := hsub hthτ
    have hτL : τ < L := hτ.2.trans_le (min_le_right _ _)
    have h1 : HasDerivWithinAt γ (V (γ τ)) (Ici τ) τ :=
      (hγ τ hτI).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτL) (Icc_subset_Icc hτI.1 le_rfl))
    have h2 := (F.hasFDerivAt_iota c (γ τ)).comp_hasDerivWithinAt τ h1
    have h3 := (H.psi_diff (H.T_sub hW.2)).hasFDerivAt.comp_hasDerivWithinAt τ h2
    have hz : fderiv ℝ ψ (F.iota c (γ τ)) (F.iotaL (V (γ τ))) = 0 := by
      rw [hV _ hthτ, ← H.B_eq hW.1 (H.sub_D (H.T_sub hW.2)), ← inner_gradient_left]
      exact H.tangent _ (H.T_sub hW.2)
    rw [hz] at h3
    exact h3
  have hcontf : ContinuousOn (fun τ => ψ (F.iota c (γ τ))) (Icc t b) := fun τ hτ => by
    have h1 : ContinuousWithinAt (fun τ => F.iota c (γ τ)) (Icc t b) τ :=
      ((F.continuous_iota c).continuousAt (x := γ τ)).comp_continuousWithinAt
        ((hcont τ (hIcc hτ)).mono hIcc)
    exact ContinuousAt.comp_continuousWithinAt (f := fun τ => F.iota c (γ τ))
      (H.psi_diff (H.T_sub (hsub (hth τ hτ)).2)).continuousAt h1
  have hconst := constant_of_has_deriv_right_zero hcontf hderiv
  have hpre : (fun τ => F.iota c (γ τ)) '' Icc t b ⊆ S₀ := by
    refine H.maximal _ (isPreconnected_Icc.image _
      ((F.continuous_iota c).comp_continuousOn (hcont.mono hIcc))) ?_
      ⟨_, ⟨t, left_mem_Icc.2 htb.le, rfl⟩, ht.1⟩
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨H.T_sub (hsub (hth τ hτ)).2, ?_⟩
    rw [hconst τ hτ]
    exact (H.level _ ht.1).2
  exact mem_of_superset (Ioo_mem_nhdsGT htb) fun τ hτ =>
    ⟨hpre ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩, (hsub (hth τ (Ioo_subset_Icc_self hτ))).1.le⟩

/-- **The contradiction.** -/
theorem false : False := by
  obtain ⟨δ, hδ, V, hVc1, hVcs, hVeq, hsub⟩ := H.exists_cutoff
  obtain ⟨w₀, hw₀⟩ := H.Cs_nonempty
  have hth : ∀ w ∈ Cs F c S₀, w ∈ thickening δ (Cs F c S₀) :=
    fun w hw => self_subset_thickening hδ _ hw
  obtain ⟨γ, α, β, hαβ, hcl, hγ, hγC⟩ := PlanarOrbit.exists_closed_orbit
    (F := fun w => ψ (F.iota c w) - c₀) hVc1 hVcs H.isCompact_Cs hw₀
    (fun q hq => by rw [hVeq q (hth q hq)]; exact H.mer_ne hq)
    (fun q hq => by simp only [sub_eq_zero]; exact (H.level _ hq.1).2)
    (fun q hq => by rw [hVeq q (hth q hq)]; exact H.transverse hq)
    (fun L γ _ h0 hγ => H.invariant hδ hVeq hsub L γ h0 hγ)
  -- the curve is Lipschitz, hence absolutely continuous
  obtain ⟨M, hM⟩ := hVc1.continuous.bounded_above_of_compact_support hVcs
  have hlip : LipschitzOnWith (Real.toNNReal M) γ (uIcc α β) := by
    rw [uIcc_of_le hαβ.le]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc α β) hγ fun t _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM _).trans (Real.le_coe_toNNReal M)
  have hac := hlip.absolutelyContinuousOnInterval
  have htr : ∀ t ∈ uIcc α β, γ t ∈ Cs F c S₀ := fun t ht => hγC t (by rwa [uIcc_of_le hαβ.le] at ht)
  -- the swept region
  set U := Swept F c Ω
  have hUD : ∀ w ∈ U, F.iota c w ∈ D := fun w hw => by
    rw [← F.circ_zero]; exact H.sub_D (hw.2 0)
  have hcircS : ∀ w ∈ Cs F c S₀, ∀ θ, F.circ c w θ ∈ S₀ := fun w hw θ => by
    have := H.circ_mem hw.1 θ
    rwa [F.proj_iota c hw.2] at this
  have htrace : γ '' uIcc α β ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨H.re_pos_Cs (htr t ht), fun θ => H.level _ (hcircS _ (htr t ht) θ) |>.1⟩
  set P : ℂ → ℝ := fun w => ⟪F.e1, B (F.iota c w)⟫
  set Q : ℂ → ℝ := fun w => ⟪F.u, B (F.iota c w)⟫
  have hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber γ α β z = 0 := by
    intro z hz
    by_cases hre : 0 < z.re
    · have : ∃ θ, F.circ c z θ ∉ Ω := by
        by_contra h
        push Not at h
        exact hz ⟨hre, h⟩
      obtain ⟨θ, hθ⟩ := this
      refine windingNumber_eq_zero_of_unbounded hac hcl
        (H.compl_conn.image _ (F.continuous_proj c).continuousOn) ?_ ?_
        ⟨_, hθ, F.proj_circ c hre.le θ⟩
      · intro hb
        obtain ⟨R, hR⟩ := hb.subset_closedBall 0
        apply NormedSpace.unbounded_univ ℝ Space
        refine (H.bounded.union (Metric.isBounded_closedBall (x := c) (r := R))).subset
          fun y _ => ?_
        by_cases hy : y ∈ Ω
        · exact Or.inl hy
        · right
          have := hR ⟨y, hy, rfl⟩
          rwa [mem_closedBall, dist_zero_right, F.norm_proj, ← dist_eq_norm] at this
      · rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨t, ht, hγt⟩
        obtain ⟨θ', hθ'⟩ := F.exists_angle c y
        apply hy
        rw [← hθ', ← hγt]
        exact (H.level _ (hcircS _ (htr t ht) θ')).1
    · refine windingNumber_eq_zero_of_unbounded hac hcl (E := {w : ℂ | w.re ≤ 0})
        ((convex_Iic (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected ?_ ?_
        (not_lt.mp hre)
      · intro hb
        obtain ⟨R, hR⟩ := hb.exists_norm_le
        have hm : ((-(|R| + 1) : ℝ) : ℂ) ∈ {w : ℂ | w.re ≤ 0} := by
          change (((-(|R| + 1) : ℝ) : ℂ)).re ≤ 0
          rw [Complex.ofReal_re]
          linarith [abs_nonneg R]
        have h1 := hR _ hm
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [abs_nonneg R])] at h1
        linarith [le_abs_self R]
      · rw [Set.disjoint_left]
        rintro w hw ⟨t, ht, rfl⟩
        exact (not_le.mpr (H.re_pos_Cs (htr t ht))) hw
  have hP : ContDiffOn ℝ 1 P U := H.contDiffOn_inner_B F.e1 hUD
  have hQ : ContDiffOn ℝ 1 Q U := H.contDiffOn_inner_B F.u hUD
  obtain ⟨hint, -, hgreen⟩ := TauCeti.Green.green_ac_winding hαβ hac hcl
    (isOpen_swept F c H.isOpen) htrace hP hQ hindex
  -- the area side vanishes since the field is curl-free
  have hcurl : ∀ z ∈ U, TauCeti.Green.curl P Q z = 0 := by
    intro z hz
    have hd := H.B_diff (hUD z hz)
    have hPd : HasFDerivAt P ((innerSL ℝ F.e1).comp ((fderiv ℝ B (F.iota c z)).comp F.iotaL))
        z := (innerSL ℝ F.e1).hasFDerivAt.comp z (hd.hasFDerivAt.comp z (F.hasFDerivAt_iota c z))
    have hQd : HasFDerivAt Q ((innerSL ℝ F.u).comp ((fderiv ℝ B (F.iota c z)).comp F.iotaL))
        z := (innerSL ℝ F.u).hasFDerivAt.comp z (hd.hasFDerivAt.comp z (F.hasFDerivAt_iota c z))
    have hc := H.vacuum.curl_eq_zero _ (hUD z hz)
    rw [fieldCurl] at hc
    have := Forms.inner_sub_inner_eq_curlOp (fderiv ℝ B (F.iota c z)) F.e1 F.u
    rw [hc, inner_zero_left] at this
    simp only [TauCeti.Green.curl, hPd.fderiv, hQd.fderiv, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, iotaL_one, iotaL_I]
    rw [real_inner_comm _ F.u, real_inner_comm _ F.e1]
    exact this
  have hzero : (∫ z in U, TauCeti.Green.windingWeight γ α β z * TauCeti.Green.curl P Q z) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [hcurl z hz, mul_zero]
  -- the circulation is positive
  have hpos : ∀ t ∈ Ioo α β, 0 < TauCeti.Green.circulationFun P Q γ t := by
    intro t ht
    have hC := hγC t (Ioo_subset_Icc_self ht)
    have hd := (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hVeq _ (hth _ hC)] at hd
    have h2 := Complex.normSq_pos.mpr (H.mer_ne hC)
    rw [Complex.normSq_apply] at h2
    simp only [TauCeti.Green.circulationFun, hd.deriv, P, Q]
    rw [real_inner_comm _ F.e1, real_inner_comm _ F.u]
    exact h2
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hint hpos hαβ
  rw [hgreen, hzero] at this
  exact lt_irrefl _ this

end Core

/-! ## The main theorem -/

theorem inner_cross_cyclic (k b x : Space) : ⟪k, cross b x⟫ = ⟪b, cross x k⟫ := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **The axis is avoided.** If `ξ × (a × (y − c)) = 0` near `p`, `ξ` is differentiable at `p`
and `p` lies on the axis `a × (p − c) = 0`, then `ξ p = 0`. -/
theorem eq_zero_of_cross_axis (F : Frame) {a : Space} (hF : a = ‖a‖ • F.u) (ha : a ≠ 0)
    {ξ : Space → Space} {c p : Space} (hξ : DifferentiableAt ℝ ξ p)
    (hev : ∀ᶠ y in 𝓝 p, cross (ξ y) (cross a (y - c)) = 0) (hp : cross a (p - c) = 0) :
    ξ p = 0 := by
  have hK : HasFDerivAt (fun y => crossBilinear a (y - c)) ((crossBilinear a).comp
      (ContinuousLinearMap.id ℝ Space)) p :=
    (crossBilinear a).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c)
  have hG := crossBilinear.hasFDerivAt_of_bilinear hξ.hasFDerivAt hK
  have h0 : HasFDerivAt (fun y => crossBilinear (ξ y) (crossBilinear a (y - c)))
      (0 : Space →L[ℝ] Space) p :=
    (hasFDerivAt_const (0 : Space) p).congr_of_eventuallyEq (hev.mono fun y hy => hy)
  have huniq := hG.unique h0
  have key : ∀ h, ⟪ξ p, h⟫ • a = ⟪ξ p, a⟫ • h := fun h => by
    have := congrArg (fun L : Space →L[ℝ] Space => L h) huniq
    simp only [add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, crossBilinear_apply, hp] at this
    change crossBilinear (ξ p) (crossBilinear a h) + crossBilinear (fderiv ℝ ξ p h) 0 =
      (0 : Space →L[ℝ] Space) h at this
    rw [map_zero, add_zero, crossBilinear_apply, crossBilinear_apply, cross_cross_bac,
      zero_apply, sub_eq_zero] at this
    exact this
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hau : ⟪a, F.u⟫ = ‖a‖ := by
    conv_lhs => rw [hF]
    rw [real_inner_smul_left, F.uu, mul_one]
  have hae1 : ⟪a, F.e1⟫ = 0 := by
    rw [hF, real_inner_smul_left, F.ue1', mul_zero]
  have hξa : ⟪ξ p, a⟫ = ‖a‖ * ⟪ξ p, F.u⟫ := by
    conv_lhs => rw [hF]
    rw [real_inner_smul_right]
  have h1 := congrArg (fun v => ⟪v, F.u⟫) (key F.e1)
  have h2 := congrArg (fun v => ⟪v, F.u⟫) (key F.e2)
  have h3 := congrArg (fun v => ⟪v, F.e1⟫) (key F.e1)
  simp only [real_inner_smul_left, hau, F.e1u, F.e2u, hae1, F.e1e1, mul_zero, mul_one] at h1 h2 h3
  have he1 : ⟪ξ p, F.e1⟫ = 0 := (mul_eq_zero.mp h1).resolve_right hna
  have he2 : ⟪ξ p, F.e2⟫ = 0 := (mul_eq_zero.mp h2).resolve_right hna
  have hu : ⟪ξ p, F.u⟫ = 0 := by
    rw [hξa] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left hna
  rw [F.decomp (ξ p), he1, he2, hu]
  simp

/-- **No weakly quasisymmetric wall (paper, Corollary [wall]), given the pole test.** Let `B` be
a vacuum field on a connected exterior domain `D` with the decay of the exterior rigidity
theorem, and let `Ω ⊆ D` be a bounded open set with connected complement. There is no weak
quasisymmetry `(ξ, ψ)` on `Ω` (with `ξ ∈ C¹`, `ψ ∈ C²`) for which the connected component of a
level set `{x ∈ Ω | ψ x = ψ x₀}` through `x₀` is compact and free of critical points of `ψ`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.not_wall_of_poleTest (hP : PoleJet.PoleTest)
    {D Ω : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ωᶜ) (hΩD : Ω ⊆ D)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hdiv : ∀ x ∈ Ω, divergence (fderiv ℝ ξ x) = 0)
    (hcross : ∀ x ∈ Ω, cross (B x) (ξ x) = -gradient ψ x)
    (hqs : ∀ x ∈ Ω, qsError B ξ x = 0) {x₀ : Space} (hx₀ : x₀ ∈ Ω)
    (hS : IsCompact (connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₀} x₀))
    (hgrad : ∀ x ∈ connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₀} x₀, gradient ψ x ≠ 0) :
    False := by
  set L := {x | x ∈ Ω ∧ ψ x = ψ x₀}
  set S₀ := connectedComponentIn L x₀
  set T := (Ω ∩ ξ ⁻¹' {0}ᶜ) ∩ (Ω ∩ B ⁻¹' {0}ᶜ)
  have hT : IsOpen T :=
    (hξ.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton).inter
      ((hB.contDiffOn.continuousOn.mono hΩD).isOpen_inter_preimage hΩ isOpen_compl_singleton)
  have hTΩ : T ⊆ Ω := fun x hx => hx.1.1
  have hS₀L : S₀ ⊆ L := connectedComponentIn_subset _ _
  have hS₀T : S₀ ⊆ T := by
    intro x hx
    have hxΩ := (hS₀L hx).1
    have hg := hgrad x hx
    refine ⟨⟨hxΩ, fun h0 => hg ?_⟩, ⟨hxΩ, fun h0 => hg ?_⟩⟩
    · rw [← neg_neg (gradient ψ x), ← hcross x hxΩ, show ξ x = 0 from h0, ← crossBilinear_apply,
        map_zero, neg_zero]
    · rw [← neg_neg (gradient ψ x), ← hcross x hxΩ, show B x = 0 from h0, ← crossBilinear_apply,
        map_zero, zero_apply, neg_zero]
  have hx₀S : x₀ ∈ S₀ := mem_connectedComponentIn ⟨hx₀, rfl⟩
  have hx₀T := hS₀T hx₀S
  have hBd : ∀ x ∈ D, DifferentiableAt ℝ B x := fun x hx =>
    (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hWQS : WeakQS B ξ ψ T :=
    { normB_diff := fun x hx => (hBd x (hΩD hx.1.1)).norm ℝ hx.2.2
      xi_diff := fun x hx =>
        (hξ.contDiffAt (hΩ.mem_nhds hx.1.1)).differentiableAt (by norm_num)
      psi_diff := fun x hx =>
        (hψ.contDiffAt (hΩ.mem_nhds hx.1.1)).differentiableAt (by norm_num)
      xi_ne := fun x hx => hx.1.2
      div_free := fun x hx => hdiv x hx.1.1
      cross_eq := fun x hx => hcross x hx.1.1
      qs := fun x hx => hqs x hx.1.1 }
  have hψT : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x := fun x hx => hψ.contDiffAt (hΩ.mem_nhds hx.1.1)
  have hne := (hB.exists_far_ne_iff hD hext).mpr ⟨x₀, hΩD hx₀, hx₀T.2.2⟩
  obtain ⟨c, a, ha, hDsym, hpar, -⟩ := hB.weakQS_parallel_of_poleTest hP hD hR hext hdec hne
    (hTΩ.trans hΩD) hT hx₀T hWQS hψT
  obtain ⟨F, hF⟩ := exists_frame ha
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hKa : ∀ y, cross a (y - c) = ‖a‖ • cross F.u (y - c) := fun y => by
    conv_lhs => rw [hF]
    rw [← crossBilinear_apply, map_smul, smul_apply, crossBilinear_apply]
  refine Core.false (F := F) (c := c) (D := D) (Ω := Ω) (T := T) (S₀ := S₀) (B := B) (ψ := ψ)
    (c₀ := ψ x₀)
    { vacuum := hB
      isOpen := hΩ
      bounded := hΩb
      compl_conn := hΩc
      sub_D := hΩD
      compact := hS
      nonempty := ⟨x₀, hx₀S⟩
      level := fun y hy => hS₀L hy
      maximal := fun s hs hsL ⟨y, hys, hyS⟩ => by
        have := hs.subset_connectedComponentIn hys hsL
        rwa [← connectedComponentIn_eq hyS] at this
      isOpen_T := hT
      sub_T := hS₀T
      T_sub := hTΩ
      smooth_psi := hψ
      sym_psi := fun x hx => by
        have h1 : ⟪cross a (x - c), gradient ψ x⟫ = 0 := by
          rw [← neg_neg (gradient ψ x), ← hcross x hx.1.1, inner_neg_right, inner_cross_cyclic,
            hpar x hx, inner_zero_right, neg_zero]
        rw [hKa, real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left hna
      sym_B := fun x hx => by
        have h1 := (hDsym x hx).2
        rw [hKa, real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left hna
      tangent := fun x hx => by
        rw [← neg_neg (gradient ψ x), ← hcross x hx, inner_neg_left, real_inner_comm,
          inner_self_cross_w, neg_zero]
      off_axis := fun x hx h0 => by
        have hxT := hS₀T hx
        refine hxT.1.2 (eq_zero_of_cross_axis F hF ha (hWQS.xi_diff x hxT)
          (Filter.mem_of_superset (hT.mem_nhds hxT) fun y hy => hpar y hy) ?_)
        rw [hKa, h0, smul_zero]
      B_ne := fun x hx => (hS₀T hx).2.2
      grad_ne := hgrad }

end PlasmaLean.Fields.Wall
