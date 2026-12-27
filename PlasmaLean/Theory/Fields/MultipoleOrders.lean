/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConeLeading
public import PlasmaLean.Theory.Fields.RankLinearization

/-!
# Every multipole order has a harmonic polynomial potential (note §13)

Part of Q-40 (N-219), step (E) of the assembly.

* `hasFPowerSeriesOnBall_trunc`: removing the first `n` terms of a power series.
* `clm_mpole_eq_zero`: a continuous linear function of the derivative (curl, divergence) that
  vanishes on `B x = ‖x‖⁻¹ u(x/‖x‖²)` near infinity vanishes on **every** multipole field
  `M_n = mpole p n` near infinity (induction on `n`, subtracting the lower multipoles).
* `exists_pot`: hence every multipole of a curl- and divergence-free field is
  `M_n = ∇(‖x‖^(−(2n−1)) F_n)` with `F_n` a harmonic polynomial, homogeneous of degree `n − 1`.
* `mpole_equivariant`: an isometry that commutes with a multipole near infinity commutes with it
  everywhere (homogeneity).
-/

open Set Metric Filter Topology InnerProductSpace MvPolynomial
open scoped RealInnerProductSpace Gradient Laplacian NNReal ENNReal ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank

/-- The series with its first `n` terms removed. -/
def truncS (p : FormalMultilinearSeries ℝ Space Space) (n : ℕ) :
    FormalMultilinearSeries ℝ Space Space := fun k => if k < n then 0 else p k

theorem truncS_apply_self (p : FormalMultilinearSeries ℝ Space Space) (n : ℕ) :
    truncS p n n = p n := by simp [truncS]

theorem hasFPowerSeriesOnBall_trunc {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) (n : ℕ) :
    HasFPowerSeriesOnBall (fun y => u y - ∑ k ∈ Finset.range n, p k (fun _ => y)) (truncS p n) 0 r
    where
  r_le := hp.r_le.trans <| by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun t _ ht => ?_
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius ht
    refine (truncS p n).le_radius_of_bound C fun k => ?_
    by_cases hk : k < n
    · simp only [truncS, hk, ite_true, norm_zero, zero_mul]
      exact (mul_nonneg (norm_nonneg _) (by positivity)).trans (hC 0)
    · simp only [truncS, hk, ite_false]; exact hC k
  r_pos := hp.r_pos
  hasSum := fun {y} hy => by
    have h1 := hp.hasSum hy
    have h2 : HasSum (fun k => if k < n then p k (fun _ => y) else 0)
        (∑ k ∈ Finset.range n, p k (fun _ => y)) := by
      have h3 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
        (s := Finset.range n)
        (f := fun k => if k < n then p k (fun _ => y) else 0) (fun k hk => by
          simp only [Finset.mem_range] at hk; simp [hk])
      rwa [Finset.sum_congr rfl (g := fun k => p k (fun _ => y))
        fun k hk => by simp [Finset.mem_range.mp hk]] at h3
    convert h1.sub h2 using 1
    · funext k
      by_cases hk : k < n <;> simp [truncS, hk]
    · simp

theorem fderiv_sub_sum {f : Space → Space} {g : ℕ → Space → Space} {x : Space} (n : ℕ)
    (hf : DifferentiableAt ℝ f x) (hg : ∀ k, DifferentiableAt ℝ (g k) x) :
    fderiv ℝ (fun z => f z - ∑ k ∈ Finset.range n, g k z) x =
      fderiv ℝ f x - ∑ k ∈ Finset.range n, fderiv ℝ (g k) x := by
  rw [fderiv_fun_sub hf (DifferentiableAt.fun_sum fun k _ => hg k), fderiv_fun_sum fun k _ => hg k]

/-- **Every multipole inherits a linear first-order identity.** If `L(DB) = 0` near infinity for
`B x = ‖x‖⁻¹ u(x/‖x‖²)`, then `L(D M_n) = 0` near infinity for every multipole `M_n`. -/
theorem clm_mpole_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : (Space →L[ℝ] Space) →L[ℝ] X) {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {ρ₀ : ℝ} (hR : ∀ x : Space, ρ₀ < ‖x‖ →
      L (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0) (n : ℕ) :
    ∃ ρ : ℝ, ∀ x : Space, ρ < ‖x‖ → L (fderiv ℝ (mpole p n) x) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  choose ρ hρ using fun k : Fin n => ih k k.isLt
  obtain ⟨s₀, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have ha0 : 0 < (s₀ : ℝ) := by exact_mod_cast hs0
  set ρ' : ℝ := max (max ρ₀ (s₀ : ℝ)⁻¹) (∑ k : Fin n, |ρ k|) with hρ'
  have hk : ∀ k : Fin n, ρ k ≤ ρ' := fun k =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun k => |ρ k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans (le_max_right _ _))
  have hpos : 0 < ρ' := (inv_pos.mpr ha0).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hdiffB : ∀ x : Space, ρ' < ‖x‖ →
      DifferentiableAt ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hpos.trans hx)
    have hmem : Potential.inv x ∈ Metric.eball (0 : Space) r := by
      rw [mem_eball_zero_iff]
      refine lt_trans ?_ hsr
      rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
        Potential.norm_inv]
      exact inv_lt_of_inv_lt₀ ha0 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx)
    have hu : DifferentiableAt ℝ u (Potential.inv x) :=
      (hp.analyticAt_of_mem hmem).differentiableAt
    exact (((contDiffAt_norm ℝ hx0 (n := 1)).inv (norm_ne_zero_iff.mpr hx0)).differentiableAt
      one_ne_zero).smul (hu.comp x ((inv_contDiffAt_top hx0).differentiableAt (by simp)))
  have hR' : ∀ x : Space, ρ' < ‖x‖ → L (fderiv ℝ (fun z => ‖z‖⁻¹ •
      (fun y => u y - ∑ k ∈ Finset.range n, p k (fun _ => y)) (Potential.inv z)) x) = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hpos.trans hx)
    have hfun : (fun z => ‖z‖⁻¹ • (fun y => u y - ∑ k ∈ Finset.range n, p k (fun _ => y))
        (Potential.inv z)) = fun z => ‖z‖⁻¹ • u (Potential.inv z) -
          ∑ k ∈ Finset.range n, mpole p k z := by
      funext z; simp [mpole, smul_sub, Finset.smul_sum]
    rw [hfun, fderiv_sub_sum n (hdiffB x hx) fun k =>
      (mpole_contDiffAt p k hx0).differentiableAt (by simp), map_sub, map_sum,
      hR x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn := Finset.mem_range.mp hk
    exact hρ ⟨k, hkn⟩ x ((‹∀ k : Fin n, ρ k ≤ ρ'› ⟨k, hkn⟩).trans_lt hx)
  have hl : ∀ k < n, ∀ y, truncS p n k (fun _ => y) = 0 := fun k hk y => by
    simp [truncS, hk]
  obtain ⟨ρ'', -, h⟩ := leading_eq_zero_of_covariant (covariant_clm L)
    (hasFPowerSeriesOnBall_trunc hp n) hl hR'
  refine ⟨ρ'', fun x hx => ?_⟩
  have := h x hx
  rwa [truncS_apply_self] at this

/-- `Bf` is linear in the polynomial. -/
theorem Bf_C_mul (L : ℕ) (c : ℝ) (H : Poly) (y : Space) :
    Bf L (C c * H) y = c • Bf L H y := by
  simp only [Bf]
  rw [← hgrad_H, ← hgrad_H, hgrad_C_mul, smul_comm]
  congr 1
  ext i
  simp

/-- **Each multipole has a harmonic polynomial potential.** For a field that is curl and
divergence free near infinity, every multipole `M_n`, `n ≥ 1`, is
`∇(‖x‖^(−(2n−1)) F)` near infinity with `F` harmonic and homogeneous of degree `n − 1`. -/
theorem exists_pot {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall u p 0 r) {ρ₀ : ℝ}
    (hcurl : ∀ i j : Fin 3, ∀ x : Space, ρ₀ < ‖x‖ →
      curlEntry i j (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0)
    (hdiv : ∀ x : Space, ρ₀ < ‖x‖ →
      divergenceCLM (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : Poly, F.IsHomogeneous (n - 1) ∧ MvPolynomial.laplacian F = 0 ∧
      ∃ ρ : ℝ, ∀ x : Space, ρ < ‖x‖ → mpole p n x = Bf (n - 1) F x := by
  choose ρc hρc using fun i j : Fin 3 => clm_mpole_eq_zero (curlEntry i j) hp (hcurl i j) n
  obtain ⟨ρd, hρd⟩ := clm_mpole_eq_zero divergenceCLM hp hdiv n
  set ρs : ℝ := max (max ρd 0) (∑ i : Fin 3, ∑ j : Fin 3, |ρc i j|) with hρs
  have hρc' : ∀ i j, ρc i j ≤ ρs := fun i j => by
    have h1 : ρc i j ≤ |ρc i j| := le_abs_self _
    have h2 : |ρc i j| ≤ ∑ j : Fin 3, |ρc i j| :=
      Finset.single_le_sum (f := fun j => |ρc i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h3 : ∑ j : Fin 3, |ρc i j| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |ρc i j| :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin 3, |ρc i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
  set U : Set Space := {x | ρs < ‖x‖} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have h0U : (0 : Space) ∉ U := fun h0 => by
    have : ρs < ‖(0 : Space)‖ := h0
    rw [norm_zero] at this
    exact absurd this (not_lt.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  have hcU : ∀ x ∈ U, ∀ i j : Fin 3, fderiv ℝ (multipole (p n)) x (basis j) i =
      fderiv ℝ (multipole (p n)) x (basis i) j := by
    intro x hx i j
    have := hρc i j x ((hρc' i j).trans_lt hx)
    rw [curlEntry_apply] at this
    exact sub_eq_zero.mp this
  have hdU : ∀ x ∈ U, divergence (fderiv ℝ (multipole (p n)) x) = 0 := fun x hx =>
    hρd x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
  have hneU : ∀ x ∈ U, x ≠ 0 := fun x hx h => h0U (h ▸ hx)
  have hh : ∀ x : Space, ρs < ‖x‖ → HarmonicAt (leadPot (p n)) x := fun x hx =>
    harmonicAt_leadPot (p n) hUo h0U hn hcU hdU hx
  refine ⟨C (-((n : ℝ)⁻¹)) * leadPoly (p n), ?_, ?_, ρs, fun x hx => ?_⟩
  · simpa using (isHomogeneous_C (Fin 3) (-((n : ℝ)⁻¹))).mul (isHomogeneous_leadPoly (p n))
  · rw [← smul_eq_C_mul, map_smul, laplacian_leadPoly hn hh, smul_zero]
  · rw [Bf_C_mul, ← gradient_leadPot_eq hn hh (hneU x hx),
      gradient_leadPot (p n) (hneU x hx) hn (hcU x hx)]
    rfl

/-- An isometry commuting with a multipole near infinity commutes with it everywhere. -/
theorem mpole_equivariant (p : FormalMultilinearSeries ℝ Space Space) (n : ℕ)
    (ρ : Space ≃ₗᵢ[ℝ] Space) {R : ℝ}
    (h : ∀ y : Space, R < ‖y‖ → mpole p n (ρ y) = ρ (mpole p n y)) (y : Space) :
    mpole p n (ρ y) = ρ (mpole p n y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [mpole]
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set t : ℝ := (|R| + 1) / ‖y‖ with ht
  have ht0 : 0 < t := by positivity
  have hty : R < ‖t • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_cancel₀ _ hny.ne']
    linarith [le_abs_self R]
  have h1 := h (t • y) hty
  rw [map_smul, show mpole p n = multipole (p n) from rfl, multipole_smul _ ht0,
    multipole_smul _ ht0, map_smul] at h1
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero _ ht0.ne')) h1

end PlasmaLean.Fields.NullCone
