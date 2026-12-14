/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.LeadingMultipole
public import PlasmaLean.Theory.Fields.Maxwell
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# The potential of the leading multipole

Part of Q-40 (N-219): the hand-off from note §10 to §11. For a multilinear `P` of degree `l ≥ 1`,
the multipole field `B_l x = ‖x‖⁻¹ P(x/‖x‖², …)` is homogeneous of degree `−(l+1)`
(`multipole_smul`), so by Euler `D B_l(x) x = −(l+1) B_l(x)` (`fderiv_multipole_self`). If it is
curl free, the potential `Φ₀ x = −⟪x, B_l x⟫ / l = −⟪x, P(x, …, x)⟫ / (l ‖x‖^(2l+1))` has
`∇Φ₀ = B_l` (`gradient_leadPot`), and if it is also divergence free, `Φ₀` is harmonic
(`harmonicAt_leadPot`).

* `VacuumField.leading_potential_of_weakQS`: **§10 complete.** A vacuum field on a connected
  region containing the exterior of a ball, decaying like `‖x‖⁻²`, not eventually zero, and weakly
  quasisymmetric on one open subset has a leading potential `Φ₀ = Q(x)/‖x‖^(2l+1)` (`Q`
  homogeneous of degree `l + 1`) that is harmonic near infinity with `R(∇Φ₀) = 0` there. This is
  the input of note §11 (there `Φ₀ = H S^(−m/2)` with `Q = S H`).
-/

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Fields.QSLinear

variable {l : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin l => Space) Space)

/-- The multipole field `‖x‖⁻¹ P(x/‖x‖², …, x/‖x‖²)`. -/
def multipole (x : Space) : Space := ‖x‖⁻¹ • P (fun _ => Potential.inv x)

theorem map_smul_diag (c : ℝ) (y : Space) : P (fun _ => c • y) = c ^ l • P (fun _ => y) := by
  rw [P.map_smul_univ (fun _ => c) (fun _ => y), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem multipole_smul {t : ℝ} (ht : 0 < t) (x : Space) :
    multipole P (t • x) = (t ^ (l + 1))⁻¹ • multipole P x := by
  simp only [multipole]
  rw [inv_smul_apply ht.ne', map_smul_diag, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    smul_smul, smul_smul]
  congr 1
  rw [mul_inv, inv_pow, pow_succ]
  ring

theorem multipole_contDiffAt {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (multipole P) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
    (P.contDiff.contDiffAt.comp x (contDiffAt_pi.2 fun _ => inv_contDiffAt_top hx))

/-- **Euler's identity** for the multipole: `D B_l(x) x = −(l+1) B_l(x)`. -/
theorem fderiv_multipole_self {x : Space} (hx : x ≠ 0) :
    fderiv ℝ (multipole P) x x = -((l : ℝ) + 1) • multipole P x := by
  have hd : HasFDerivAt (multipole P) (fderiv ℝ (multipole P) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((multipole_contDiffAt P hx).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => multipole P (t • x)) (fderiv ℝ (multipole P) x x) 1 := by
    have h := HasFDerivAt.comp_hasDerivAt (1 : ℝ) hd hl
    exact h
  have hpow : HasDerivAt (fun t : ℝ => (t ^ (l + 1))⁻¹) (-((l : ℝ) + 1)) 1 := by
    have := (hasDerivAt_pow (l + 1) (1 : ℝ)).inv (by simp)
    convert this using 1
    simp
  have h2 : HasDerivAt (fun t : ℝ => (t ^ (l + 1))⁻¹ • multipole P x)
      (-((l : ℝ) + 1) • multipole P x) 1 := hpow.smul_const _
  have h2' : HasDerivAt (fun t : ℝ => multipole P (t • x))
      (-((l : ℝ) + 1) • multipole P x) 1 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht
    exact multipole_smul P ht x
  exact h1.unique h2'

/-- A derivative with symmetric Jacobian matrix is a symmetric operator. -/
theorem inner_symm_of_entries (L : Space →L[ℝ] Space)
    (h : ∀ i j : Fin 3, L (basis j) i = L (basis i) j) (v w : Space) :
    ⟪L v, w⟫ = ⟪v, L w⟫ := by
  rw [inner_coords, inner_coords, clm_apply_coords L v 0, clm_apply_coords L v 1,
    clm_apply_coords L v 2, clm_apply_coords L w 0, clm_apply_coords L w 1,
    clm_apply_coords L w 2, h 1 0, h 2 0, h 2 1]
  ring

/-- The potential of the leading multipole, `Φ₀ x = −⟪x, B_l x⟫ / l`. -/
def leadPot (x : Space) : ℝ := -((l : ℝ)⁻¹) * ⟪x, multipole P x⟫

theorem leadPot_eq (x : Space) :
    leadPot P x = -((l : ℝ)⁻¹) * ⟪x, P (fun _ => x)⟫ / ‖x‖ ^ (2 * l + 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [leadPot, multipole]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [leadPot, multipole]
  rw [inv_eq_inv_sq, map_smul_diag, smul_smul, inner_smul_right, inv_pow, ← pow_mul]
  field_simp
  ring

theorem leadPot_contDiffAt {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (leadPot P) x :=
  contDiffAt_const.mul (contDiffAt_id.inner ℝ (multipole_contDiffAt P hx))

/-- **`∇Φ₀ = B_l`** where the multipole is curl free. -/
theorem fderiv_leadPot_apply {x : Space} (hx : x ≠ 0) (hl : 1 ≤ l)
    (hc : ∀ i j : Fin 3, fderiv ℝ (multipole P) x (basis j) i =
      fderiv ℝ (multipole P) x (basis i) j) (v : Space) :
    fderiv ℝ (leadPot P) x v = ⟪multipole P x, v⟫ := by
  have hd : HasFDerivAt (multipole P) (fderiv ℝ (multipole P) x) x :=
    ((multipole_contDiffAt P hx).differentiableAt (by simp)).hasFDerivAt
  have h := ((hasFDerivAt_id x).inner ℝ hd).const_mul (-((l : ℝ)⁻¹))
  rw [show leadPot P = fun y => -((l : ℝ)⁻¹) * ⟪id y, multipole P y⟫ from rfl, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id,
    smul_eq_mul]
  have hsym : ⟪x, fderiv ℝ (multipole P) x v⟫ = ⟪fderiv ℝ (multipole P) x x, v⟫ :=
    (inner_symm_of_entries _ hc x v).symm
  rw [hsym, fderiv_multipole_self P hx, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm v]
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hl)
  field_simp
  ring

theorem gradient_leadPot {x : Space} (hx : x ≠ 0) (hl : 1 ≤ l)
    (hc : ∀ i j : Fin 3, fderiv ℝ (multipole P) x (basis j) i =
      fderiv ℝ (multipole P) x (basis i) j) :
    gradient (leadPot P) x = multipole P x := by
  have h : fderiv ℝ (leadPot P) x = toDual ℝ Space (multipole P x) := by
    ext v
    rw [fderiv_leadPot_apply P hx hl hc, toDual_apply_apply]
  rw [gradient, h, LinearIsometryEquiv.symm_apply_apply]

/-- **`Φ₀` is harmonic** on an open region where the multipole is curl and divergence free. -/
theorem harmonicAt_leadPot {U : Set Space} (hU : IsOpen U) (h0 : (0 : Space) ∉ U) (hl : 1 ≤ l)
    (hc : ∀ x ∈ U, ∀ i j : Fin 3, fderiv ℝ (multipole P) x (basis j) i =
      fderiv ℝ (multipole P) x (basis i) j)
    (hdiv : ∀ x ∈ U, divergence (fderiv ℝ (multipole P) x) = 0) {x : Space} (hx : x ∈ U) :
    HarmonicAt (leadPot P) x := by
  have hne : ∀ y ∈ U, y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have hlap : ∀ y ∈ U, Δ (leadPot P) y = 0 := by
    intro y hy
    have hy0 := hne y hy
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (leadPot P)) y :=
      ((leadPot_contDiffAt P hy0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff]
    have hcomp : ∀ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ (leadPot P) z
        ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) y
        ((EuclideanSpace.basisFun (Fin 3) ℝ) i) =
        fderiv ℝ (multipole P) y (basis i) i := by
      intro i
      have hev : (fun z => fderiv ℝ (leadPot P) z
          ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) =ᶠ[𝓝 y]
          fun z => EuclideanSpace.proj i (multipole P z) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        rw [fderiv_leadPot_apply P (hne z hz) hl (hc z hz)]
        simp [EuclideanSpace.inner_single_right]
      have hd : HasFDerivAt (multipole P) (fderiv ℝ (multipole P) y) y :=
        ((multipole_contDiffAt P hy0).differentiableAt (by simp)).hasFDerivAt
      have hpd : HasFDerivAt (fun z => EuclideanSpace.proj i (multipole P z))
          ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ (multipole P) y)) y :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y hd
      rw [hev.fderiv_eq, hpd.fderiv]
      simp
    simp only [hcomp, Fin.sum_univ_three]
    have := hdiv y hy
    rw [divergence_apply] at this
    exact this
  refine ⟨(leadPot_contDiffAt P (hne x hx)).of_le (by simp), ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hlap y hy

/-- The Jacobian entry difference `M ↦ (M e_j)_i − (M e_i)_j` as a continuous linear functional. -/
def curlEntry (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (basis j)) -
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (basis i))

theorem curlEntry_apply (i j : Fin 3) (M : Space →L[ℝ] Space) :
    curlEntry i j M = M (basis j) i - M (basis i) j := by
  simp [curlEntry]

/-- The same, with the rank identity `R(B) = 0` on `D` as hypothesis in place of weak
quasisymmetry. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_potential_of_rank {D : Set Space}
    {B : Space → Space} (hB : PlasmaLean.Vacuum.VacuumField D B) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ), 1 ≤ l ∧
      (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      (∃ y, p l (fun _ => y) ≠ 0) ∧ (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧
      ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        HarmonicAt (leadPot (p l)) x ∧ gradient (leadPot (p l)) x = multipole (p l) x ∧
        rankForm (gradient (leadPot (p l))) x = 0 ∧
        leadPot (p l) x = -((l : ℝ)⁻¹) * ⟪x, p l (fun _ => x)⟫ / ‖x‖ ^ (2 * l + 1) := by
  have hH : HarmonicOnNhd B {x : Space | R < ‖x‖} := fun x hx => hB.harmonicOnNhd x (hext hx)
  obtain ⟨p, l, ρ, hρ, hl1, hu, hpl, hlow, hsum, hrankl, hL⟩ :=
    QSRank.exists_leading_multipole hR hH hdec hne (ρ₀ := R)
      (fun x hx => hrank x (hext hx))
  -- curl and divergence of the leading multipole vanish near infinity
  have hcurlB : ∀ i j : Fin 3, ∀ x : Space, R < ‖x‖ → curlEntry i j (fderiv ℝ B x) = 0 := by
    intro i j x hx
    have hc := (PlasmaLean.Vacuum.curlOp_eq_zero_iff _).1 (hB.curl_eq_zero x (hext hx)) i j
    rw [curlEntry_apply]
    exact sub_eq_zero.mpr hc
  have hdivB : ∀ x : Space, R < ‖x‖ → divergenceCLM (fderiv ℝ B x) = 0 := by
    intro x hx
    have hd := hB.div_eq_zero x (hext hx)
    rw [PlasmaLean.Vacuum.fieldDiv, PlasmaLean.Vacuum.divOp_apply] at hd
    rw [← divergence, divergence_apply]
    exact hd
  choose ρc hρc using fun i j : Fin 3 => hL (curlEntry i j) R (hcurlB i j)
  obtain ⟨ρd, hρd⟩ := hL divergenceCLM R hdivB
  set ρs : ℝ := max (max ρ 0) (max ρd (∑ i : Fin 3, ∑ j : Fin 3, |ρc i j|)) with hρs
  have hρc' : ∀ i j, ρc i j ≤ ρs := fun i j => by
    have h1 : ρc i j ≤ |ρc i j| := le_abs_self _
    have h2 : |ρc i j| ≤ ∑ j : Fin 3, |ρc i j| :=
      Finset.single_le_sum (f := fun j => |ρc i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h3 : ∑ j : Fin 3, |ρc i j| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |ρc i j| :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin 3, |ρc i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans ((le_max_right _ _).trans (le_max_right _ _))))
  set U : Set Space := {x | ρs < ‖x‖} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have h0U : (0 : Space) ∉ U := fun h0 => by
    have : ρs < ‖(0 : Space)‖ := h0
    rw [norm_zero] at this
    exact absurd this (not_lt.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  have hcU : ∀ x ∈ U, ∀ i j : Fin 3, fderiv ℝ (multipole (p l)) x (basis j) i =
      fderiv ℝ (multipole (p l)) x (basis i) j := by
    intro x hx i j
    have := hρc i j x ((hρc' i j).trans_lt hx)
    rw [curlEntry_apply] at this
    exact sub_eq_zero.mp this
  have hdU : ∀ x ∈ U, divergence (fderiv ℝ (multipole (p l)) x) = 0 := fun x hx =>
    hρd x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
  have hneU : ∀ x ∈ U, x ≠ 0 := fun x hx h => h0U (h ▸ hx)
  refine ⟨p, l, ρs, hl1, hu, hpl, hlow, fun x hx => ⟨?_, ?_, ?_, ?_, leadPot_eq _ x⟩⟩
  · exact hsum x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
  · exact harmonicAt_leadPot (p l) hUo h0U hl1 hcU hdU hx
  · exact gradient_leadPot (p l) (hneU x hx) hl1 (hcU x hx)
  · rw [← hrankl x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)]
    apply rankForm_congr
    filter_upwards [hUo.mem_nhds hx] with z hz
    exact gradient_leadPot (p l) (hneU z hz) hl1 (hcU z hz)

/-- **Note §10, complete.** Let `B` be a vacuum field on a connected region `D` containing the
exterior `‖x‖ > R` of a ball, with `‖B x‖ ≤ C ‖x‖⁻²` there and `B` not eventually zero, weakly
quasisymmetric on a nonempty open `T ⊆ D`. Then `B x = Σ_k ‖x‖⁻¹ p_k(x/‖x‖²)` near infinity with
a first nonzero term of degree `l ≥ 1`, and the leading potential
`Φ₀ x = −⟪x, p_l(x, …, x)⟫ / (l ‖x‖^(2l+1))` is harmonic near infinity, with `∇Φ₀ = B_l` (the
leading multipole) and `R(∇Φ₀) = 0` there. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_potential_of_weakQS {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : PlasmaLean.Vacuum.VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ), 1 ≤ l ∧
      (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      (∃ y, p l (fun _ => y) ≠ 0) ∧ (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧
      ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        HarmonicAt (leadPot (p l)) x ∧ gradient (leadPot (p l)) x = multipole (p l) x ∧
        rankForm (gradient (leadPot (p l))) x = 0 ∧
        leadPot (p l) x = -((l : ℝ)⁻¹) * ⟪x, p l (fun _ => x)⟫ / ‖x‖ ^ (2 * l + 1) :=
  hB.leading_potential_of_rank hR hext hdec hne
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ)

end PlasmaLean.Fields.QSRank
