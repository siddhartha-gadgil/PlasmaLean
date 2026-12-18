/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorOrbitPeriod
public import PlasmaLean.Theory.Fields.ExteriorPrimitive
public import TauCeti.Topology.FilledHull

/-!
# An innermost closed line in a plane through the axis

This is the step "choose an innermost circle `C`" in the proof of Theorem 1.2 of the illustrated
exterior-rigidity manuscript (Gadgil–Pingali, `sources/ExteriorRigidity-illustrated.tex`,
Section `geometry`). Under the rotation symmetry about the line `c + ℝ a`, every field line on
the magnetic torus stays in the plane through the axis that contains it
(`MagneticTorus.plane_invariant`). All lines close with a common period `A`.

We choose the line through a point `p₀` that minimizes, over all lines, the largest axial
height `⟪a, x - c⟫` reached by the line. In linear coordinates `planePi` on its plane the line is
a closed curve `γ`, injective on `[0, 1)`, and **no point of the torus lies in the filled hull of
`γ` off `γ` itself** (`MagneticTorus.exists_innermost`). Indeed, a torus point there would lie on
a line of the same plane, trapped in a bounded complementary component of `γ`, and every point of
such a component has smaller height than some point of `γ`.

The manuscript takes a half-plane at a regular value of the angle map (by Sard) and an innermost
of the finitely many circles. The minimization used here needs neither Sard's theorem nor the
transversality; it uses only that the lines close and stay in their planes.
-/

@[expose] public section

open Set Filter Topology Metric Bornology
open scoped RealInnerProductSpace

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.PoleJet PlasmaLean.Fields.TorusFlow
open TauCeti

/-! ## An orthogonal frame adapted to the axis -/

section Frame

theorem frame_inner_aN (a r : Space) : ⟪a, cross a r⟫ = 0 := by
  simp only [inner_coords, (cross_coords a r).1, (cross_coords a r).2.1, (cross_coords a r).2.2]
  ring

theorem frame_inner_aW (a r : Space) : ⟪a, cross (cross a r) a⟫ = 0 := by
  simp only [inner_coords, (cross_coords a r).1, (cross_coords a r).2.1,
    (cross_coords a r).2.2, (cross_coords (cross a r) a).1, (cross_coords (cross a r) a).2.1,
    (cross_coords (cross a r) a).2.2]
  ring

theorem frame_inner_WN (a r : Space) : ⟪cross (cross a r) a, cross a r⟫ = 0 := by
  simp only [inner_coords, (cross_coords a r).1, (cross_coords a r).2.1,
    (cross_coords a r).2.2, (cross_coords (cross a r) a).1, (cross_coords (cross a r) a).2.1,
    (cross_coords (cross a r) a).2.2]
  ring

theorem frame_inner_WW (a r : Space) :
    ⟪cross (cross a r) a, cross (cross a r) a⟫ = ⟪a, a⟫ * ⟪cross a r, cross a r⟫ := by
  simp only [inner_coords, (cross_coords a r).1, (cross_coords a r).2.1,
    (cross_coords a r).2.2, (cross_coords (cross a r) a).1, (cross_coords (cross a r) a).2.1,
    (cross_coords (cross a r) a).2.2]
  ring

/-- The decomposition of a vector in the orthogonal frame `a`, `N = a × r`, `W = N × a`. -/
theorem frame_decomp (a r u : Space) :
    (⟪a, a⟫ * ⟪cross a r, cross a r⟫) • u =
      (⟪a, u⟫ * ⟪cross a r, cross a r⟫) • a + (⟪cross a r, u⟫ * ⟪a, a⟫) • cross a r +
        ⟪cross (cross a r) a, u⟫ • cross (cross a r) a := by
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, inner_coords]
  fin_cases i <;>
  simp [(cross_coords a r).1, (cross_coords a r).2.1, (cross_coords a r).2.2,
    (cross_coords (cross a r) a).1, (cross_coords (cross a r) a).2.1,
    (cross_coords (cross a r) a).2.2] <;> ring

end Frame

/-! ## Coordinates on the plane through the axis and a point -/

section Plane

variable (a c x₀ : Space)

/-- The normal `a × (x₀ - c)` of the plane through the axis `c + ℝ a` and the point `x₀`. -/
def planeN : Space := cross a (x₀ - c)

/-- The direction `(a × (x₀ - c)) × a` of that plane perpendicular to the axis. -/
def planeW : Space := cross (planeN a c x₀) a

/-- Linear coordinates on the plane: the axial height `⟪a, x - c⟫` and `⟪W, x - c⟫`. -/
noncomputable def planePi (x : Space) : ℂ :=
  (⟪a, x - c⟫ : ℂ) + (⟪planeW a c x₀, x - c⟫ : ℂ) * Complex.I

/-- The parametrization of the plane inverse to `planePi`. -/
noncomputable def planeIota (z : ℂ) : Space :=
  c + ((z.re / ⟪a, a⟫) • a +
    (z.im / (⟪a, a⟫ * ⟪planeN a c x₀, planeN a c x₀⟫)) • planeW a c x₀)

@[simp] theorem planePi_re (x : Space) : (planePi a c x₀ x).re = ⟪a, x - c⟫ := by
  simp [planePi]

@[simp] theorem planePi_im (x : Space) : (planePi a c x₀ x).im = ⟪planeW a c x₀, x - c⟫ := by
  simp [planePi]

theorem continuous_planePi : Continuous (planePi a c x₀) := by
  unfold planePi
  fun_prop

theorem continuous_planeIota : Continuous (planeIota a c x₀) := by
  unfold planeIota
  fun_prop

theorem planeIota_mem (z : ℂ) : ⟪planeIota a c x₀ z - c, planeN a c x₀⟫ = 0 := by
  simp only [planeIota, add_sub_cancel_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, planeW, planeN, frame_inner_aN, frame_inner_WN]
  ring

variable {a c x₀}

theorem planePi_planeIota (ha : a ≠ 0) (hN : planeN a c x₀ ≠ 0) (z : ℂ) :
    planePi a c x₀ (planeIota a c x₀ z) = z := by
  have haa : ⟪a, a⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hNN : ⟪planeN a c x₀, planeN a c x₀⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hWW := frame_inner_WW a (x₀ - c)
  have haW := frame_inner_aW a (x₀ - c)
  simp only [planeN] at hNN ⊢
  apply Complex.ext
  · simp only [planePi_re, planeIota, add_sub_cancel_left, inner_add_right, inner_smul_right,
      planeW, planeN, haW]
    field_simp
    ring
  · simp only [planePi_im, planeIota, add_sub_cancel_left, inner_add_right, inner_smul_right,
      planeW, planeN, hWW, real_inner_comm a (cross (cross a (x₀ - c)) a), haW]
    field_simp
    ring

theorem planeIota_planePi (ha : a ≠ 0) (hN : planeN a c x₀ ≠ 0) {x : Space}
    (hx : ⟪x - c, planeN a c x₀⟫ = 0) : planeIota a c x₀ (planePi a c x₀ x) = x := by
  have haa : ⟪a, a⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hNN : ⟪planeN a c x₀, planeN a c x₀⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hd := frame_decomp a (x₀ - c) (x - c)
  rw [real_inner_comm] at hx
  simp only [planeN] at hd hx hNN ⊢
  rw [hx, zero_mul, zero_smul, add_zero] at hd
  ext i
  have hi := congrArg (· i) hd
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hi
  simp only [planeIota, planePi_re, planePi_im, planeW, planeN, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp
  linear_combination (-1) * hi

end Plane

/-! ## Two facts about filled hulls in the plane -/

/-- A point of the filled hull off `K` lies strictly to the left of some point of `K`: otherwise
the horizontal ray to the right would lie in a bounded component of `Kᶜ`. -/
theorem exists_re_gt_of_mem_filledHull {K : Set ℂ} {z : ℂ} (hz : z ∈ filledHull K)
    (hzK : z ∉ K) : ∃ w ∈ K, z.re < w.re := by
  by_contra h
  push Not at h
  set R : Set ℂ := (fun t : ℝ => z + t) '' Ici 0
  have hRc : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => z + t).continuousOn
  have hzR : z ∈ R := ⟨0, le_rfl, by simp⟩
  have hRK : R ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hK
    have h1 := h _ hK
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    have ht0 : t = 0 := le_antisymm (by linarith) ht
    subst ht0
    simp only [Complex.ofReal_zero, add_zero] at hK
    exact hzK hK
  have hb : IsBounded R :=
    (mem_filledHull_iff.mp hz).subset (hRc.subset_connectedComponentIn hzR hRK)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have ht : (0 : ℝ) ≤ |C| + ‖z‖ + 1 := by positivity
  have h1 := hC _ ⟨_, ht, rfl⟩
  have h2 : ‖((|C| + ‖z‖ + 1 : ℝ) : ℂ)‖ ≤ ‖z + ((|C| + ‖z‖ + 1 : ℝ) : ℂ)‖ + ‖z‖ := by
    calc ‖((|C| + ‖z‖ + 1 : ℝ) : ℂ)‖ = ‖(z + ((|C| + ‖z‖ + 1 : ℝ) : ℂ)) - z‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h2
  linarith [le_abs_self C]

/-! ## The innermost line -/

variable {D : Set Space} {B : Space → Space} {F : P → Space} {a c : Space}

/-- Joint continuity of the flow of a periodic field. -/
theorem continuous_flow_joint {V : P → P} (hV : PField V) :
    Continuous fun x : P × ℝ => flow hV x.2 x.1 := by
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  obtain ⟨M, hM0, hM⟩ := hV.exists_bound
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  set E := Real.exp (K * |x.2|)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨min (ε / (2 * E)) (ε / (2 * (M + 1))), by positivity, fun y hy => ?_⟩
  rw [Prod.dist_eq] at hy
  have h1 : dist y.1 x.1 < ε / (2 * E) := (le_max_left _ _).trans_lt (hy.trans_le (min_le_left _ _))
  have h2 : dist y.2 x.2 < ε / (2 * (M + 1)) :=
    (le_max_right _ _).trans_lt (hy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h2
  have h3 : M * |y.2 - x.2| ≤ ε / 2 := by
    calc M * |y.2 - x.2| ≤ (M + 1) * (ε / (2 * (M + 1))) := by
          gcongr
          linarith
      _ = ε / 2 := by field_simp
  have h4 : dist y.1 x.1 * E < ε / 2 := by
    calc dist y.1 x.1 * E < ε / (2 * E) * E := by gcongr
      _ = ε / 2 := by field_simp
  calc dist (flow hV y.2 y.1) (flow hV x.2 x.1)
      ≤ dist (flow hV y.2 y.1) (flow hV x.2 y.1) + dist (flow hV x.2 y.1) (flow hV x.2 x.1) :=
        dist_triangle _ _ _
    _ ≤ M * |y.2 - x.2| + dist y.1 x.1 * E :=
        add_le_add (by rw [dist_eq_norm]; exact norm_flow_sub_le hV hM _ _ _)
          (dist_flow_le hV hK _ _ _)
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Every time is a multiple of the period plus a time in `[0, 1)` periods. -/
theorem exists_reduce {V : P → P} (hV : PField V) {A : ℝ} (hA : 0 < A) {k : P} (hk : k ∈ latt)
    (hkA : ∀ p, flow hV A p = p + k) (t : ℝ) (p : P) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ j ∈ latt, flow hV t p = flow hV (A * u) p + j := by
  set n := ⌊t / A⌋
  refine ⟨t / A - n,
    ⟨by linarith [Int.floor_le (t / A)], by linarith [Int.lt_floor_add_one (t / A)]⟩,
    (n : ℝ) • k, zsmul_mem_latt n hk, ?_⟩
  have ht : t = n * A + A * (t / A - n) := by field_simp; ring
  conv_lhs => rw [ht, flow_add, flow_int_mul hV hkA, flow_add_latt hV _ p (zsmul_mem_latt n hk)]

namespace MagneticTorus

variable (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) (hV : PField (wX B F))
include hT

/-- The largest axial height `⟪a, x - c⟫` over one period of the line through `F p`. -/
noncomputable def maxHeight (a c : Space) (A : ℝ) (p : P) : ℝ :=
  sSup ((fun s => ⟪a, F (flow hV s p) - c⟫) '' Icc 0 A)

omit hT in
theorem continuous_maxHeight (hT : MagneticTorus D B F) (A : ℝ) :
    Continuous (maxHeight (F := F) hV a c A) := by
  refine isCompact_Icc.continuous_sSup (f := fun p s => ⟪a, F (flow hV s p) - c⟫) ?_
  change Continuous fun x : P × ℝ => ⟪a, F (flow hV x.2 x.1) - c⟫
  exact continuous_const.inner ((hT.continuous.comp (continuous_flow_joint hV)).sub
    continuous_const)

theorem maxHeight_periodic (A : ℝ) : Periodic2 (maxHeight (F := F) hV a c A) := by
  intro p j hj
  unfold maxHeight
  congr 1
  refine image_congr fun s _ => ?_
  rw [flow_add_latt hV s p hj, hT.periodic _ j hj]

variable {hV} {A : ℝ} (hA : 0 < A) {k : P} (hk : k ∈ latt) (hkA : ∀ p, flow hV A p = p + k)
include hA hk hkA

theorem height_le_maxHeight (p : P) (t : ℝ) :
    ⟪a, F (flow hV t p) - c⟫ ≤ maxHeight hV a c A p := by
  obtain ⟨u, hu, j, hj, ht⟩ := exists_reduce hV hA hk hkA t p
  have hcpt : IsCompact ((fun s => ⟪a, F (flow hV s p) - c⟫) '' Icc 0 A) :=
    isCompact_Icc.image (continuous_const.inner ((hT.continuous_line hV p).sub continuous_const))
  rw [ht, hT.periodic _ j hj]
  exact le_csSup hcpt.bddAbove ⟨A * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩

omit hk hkA in
theorem exists_eq_maxHeight (p : P) :
    ∃ s, ⟪a, F (flow hV s p) - c⟫ = maxHeight hV a c A p := by
  have hcpt : IsCompact ((fun s => ⟪a, F (flow hV s p) - c⟫) '' Icc 0 A) :=
    isCompact_Icc.image (continuous_const.inner ((hT.continuous_line hV p).sub continuous_const))
  obtain ⟨s, -, hs⟩ := hcpt.sSup_mem ((nonempty_Icc.mpr hA.le).image _)
  exact ⟨s, hs⟩

include hR

/-- **An innermost closed line.** There is a line through `F p₀`, a closed curve `γ` in linear
coordinates on its plane through the axis with parametrization `ι`, injective on `[0, 1)`, such
that no torus point lies in the filled hull of `γ` off `γ`. -/
theorem exists_innermost (hfix : ∀ s p, p ∈ Fix hV s ↔ ∃ n : ℤ, s = n * A) :
    ∃ p₀ : P, ∃ ι : ℂ → Space, ∃ γ : ℝ → ℂ, Continuous ι ∧ Continuous γ ∧ γ 1 = γ 0 ∧
      InjOn γ (Ico 0 1) ∧ (∀ s, ι (γ s) = F (flow hV (A * s) p₀)) ∧
      ∀ q, ∀ z ∈ filledHull (γ '' Icc 0 1), z ∉ γ '' Icc 0 1 → ι z ≠ F q := by
  obtain ⟨p₀, hp₀⟩ := ((hT.maxHeight_periodic hV (a := a) (c := c) A).comp
    (fun x : ℝ => -x)).exists_isMax ((hT.continuous_maxHeight hV A).neg)
  have hmin : ∀ q, maxHeight hV a c A p₀ ≤ maxHeight hV a c A q := fun q => by
    have := hp₀ q
    simp only [Function.comp] at this
    linarith
  set x₀ := F p₀
  have ha : a ≠ 0 := hR.ne
  have hN : planeN a c x₀ ≠ 0 := hT.rot_ne_zero hR p₀
  have haN : ⟪a, planeN a c x₀⟫ = 0 := frame_inner_aN _ _
  -- lines through points of the plane stay in the plane
  have hinv : ∀ q, ⟪F q - c, planeN a c x₀⟫ = 0 → ∀ t,
      ⟪F (flow hV t q) - c, planeN a c x₀⟫ = 0 := fun q hq t =>
    hT.plane_invariant hR hV haN hq t
  have hp₀N : ⟪F p₀ - c, planeN a c x₀⟫ = 0 := inner_self_rot a _
  set π := planePi a c x₀
  set ι := planeIota a c x₀
  have hιπ : ∀ t, ι (π (F (flow hV t p₀))) = F (flow hV t p₀) := fun t =>
    planeIota_planePi ha hN (hinv p₀ hp₀N t)
  set γ : ℝ → ℂ := fun s => π (F (flow hV (A * s) p₀))
  have hγc : Continuous γ := (continuous_planePi a c x₀).comp
    ((hT.continuous_line hV p₀).comp (continuous_const.mul continuous_id))
  -- every point of the line is a point of `γ` on `[0, 1)`
  have hon : ∀ t, ∃ u ∈ Icc (0 : ℝ) 1, F (flow hV t p₀) = F (flow hV (A * u) p₀) := fun t => by
    obtain ⟨u, hu, j, hj, ht⟩ := exists_reduce hV hA hk hkA t p₀
    exact ⟨u, Ico_subset_Icc_self hu, by rw [ht, hT.periodic _ j hj]⟩
  refine ⟨p₀, ι, γ, continuous_planeIota a c x₀, hγc, ?_, ?_, fun s => hιπ _, ?_⟩
  · simp only [γ, mul_one, mul_zero, flow_zero, hkA, hT.periodic _ k hk]
  · intro s hs s' hs' h
    have hF : F (flow hV (A * s) p₀) = F (flow hV (A * s') p₀) := by
      rw [← hιπ (A * s), ← hιπ (A * s')]
      exact congrArg ι h
    have hlat := hT.inj _ _ hF
    have hmem : flow hV (A * s) p₀ ∈ Fix hV (A * (s' - s)) := by
      change flow hV (A * (s' - s)) (flow hV (A * s) p₀) - flow hV (A * s) p₀ ∈ latt
      rwa [← flow_add, show A * s + A * (s' - s) = A * s' by ring]
    obtain ⟨n, hn⟩ := (hfix _ _).1 hmem
    have hn' : s' - s = n := by
      have := mul_left_cancel₀ hA.ne' (hn.trans (mul_comm _ _))
      linarith
    have h1 : (n : ℝ) < 1 := by rw [← hn']; linarith [hs.1, hs'.2]
    have h2 : (-1 : ℝ) < n := by rw [← hn']; linarith [hs.2, hs'.1]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have : n = 0 := by omega
    subst this
    simp only [Int.cast_zero] at hn'
    linarith
  · intro q z hz hzC hιz
    have hq : ⟪F q - c, planeN a c x₀⟫ = 0 := by rw [← hιz]; exact planeIota_mem a c x₀ z
    have hπq : π (F q) = z := by rw [← hιz]; exact planePi_planeIota ha hN z
    set S : Set ℂ := range fun t => π (F (flow hV t q))
    have hSc : IsPreconnected S := isPreconnected_range
      ((continuous_planePi a c x₀).comp (hT.continuous_line hV q))
    have hzS : z ∈ S := ⟨0, by simp only [flow_zero, hπq]⟩
    have hSC : Disjoint S (γ '' Icc 0 1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨u, -, hu⟩
      have hF : F (flow hV (A * u) p₀) = F (flow hV t q) := by
        rw [← hιπ (A * u), ← planeIota_planePi ha hN (hinv q hq t)]
        exact congrArg ι hu
      obtain ⟨j, hj, hjq⟩ : ∃ j ∈ latt, q = flow hV (A * u - t) p₀ + j := by
        refine ⟨flow hV t q - flow hV (A * u) p₀, hT.inj _ _ hF, ?_⟩
        rw [sub_eq_add_neg, flow_add, ← flow_add_latt hV _ _ (hT.inj _ _ hF), add_sub_cancel,
          flow_neg_flow]
      obtain ⟨v, hv, hv'⟩ := hon (A * u - t)
      apply hzC
      refine ⟨v, hv, ?_⟩
      simp only [γ]
      rw [← hv', ← hπq, hjq, hT.periodic _ j hj]
    have hSH : S ⊆ filledHull (γ '' Icc 0 1) := hSc.subset_filledHull hSC ⟨z, hzS, hz⟩
    obtain ⟨s, hs⟩ := hT.exists_eq_maxHeight hA (a := a) (c := c) q
    have hyS : π (F (flow hV s q)) ∈ S := ⟨s, rfl⟩
    obtain ⟨w, ⟨u, -, rfl⟩, hlt⟩ := exists_re_gt_of_mem_filledHull (hSH hyS)
      (Set.disjoint_left.mp hSC hyS)
    simp only [γ, π, planePi_re] at hlt
    have := hT.height_le_maxHeight hA hk hkA (a := a) (c := c) p₀ (A * u)
    linarith [hmin q]

end MagneticTorus

end PlasmaLean.Fields.MagTorus
