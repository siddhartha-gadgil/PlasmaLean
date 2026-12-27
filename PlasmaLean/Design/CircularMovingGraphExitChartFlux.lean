/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExitChart

/-! # Outgoing wall flux of a first exit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory Fields Filter
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}

/-- Normal and surface density of a regular wall. The sign of the chart
orientation may vary. Local defining functions are nonpositive inside. -/
structure ExitChart.Outward (w : ExitChart U K A) (N : ℝ × ℝ → Space)
    (J : ℝ × ℝ → ℝ) : Prop where
  unit : ∀ y ∈ A, ‖N y‖ = 1
  area : ∀ y ∈ A, 0 < J y
  orientation : ∀ y ∈ A, ∃ σ : ℝ, |σ| = J y ∧
    cross (fderiv ℝ K y (1,0)) (fderiv ℝ K y (0,1)) = σ • N y
  local_eq : ∀ y ∈ A, ∃ (g : Space → ℝ) (b : ℝ), 0 < b ∧
    HasFDerivAt g (b • innerSL ℝ (N y)) (K y) ∧ g (K y) = 0 ∧
    ∀ᶠ x in 𝓝 (K y), x ∈ U → g x ≤ 0

private theorem outward_at {t : ℝ} (pt : 0 < t) {p : ℝ → Space} {v : Space}
    (dp : HasDerivAt p v t) (inside : ∀ a ∈ Ico 0 t, p a ∈ U)
    {g : Space → ℝ} {n : Space} {b : ℝ} (pb : 0 < b)
    (dg : HasFDerivAt g (b • innerSL ℝ n) (p t)) (zero : g (p t) = 0)
    (side : ∀ᶠ x in 𝓝 (p t), x ∈ U → g x ≤ 0) : 0 ≤ ⟪n,v⟫ := by
  have d : HasDerivAt (g ∘ p) (b * ⟪n,v⟫) t := dg.comp_hasDerivAt t dp
  apply nonneg_of_mul_nonneg_right _ pb
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).1 ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds pt),eventually_nhdsWithin_of_eventually_nhds
      (dp.continuousAt.eventually side)] with r hr lo z
  have lt : r < t := hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr ((z (inside r ⟨lo.le,lt⟩)).trans zero.ge))
    (sub_nonpos.mpr lt.le)

variable {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}
  {F : ModalFlow B ψ m q} {z : V} {h : ℝ}

/-- The first exit has nonnegative outward normal velocity. -/
theorem ExitChart.Outward.outgoing (a : w.Outward N J) {p : PhasePoint}
    (hp : p ∈ F.exitPiece z U K A h) :
    0 ≤ ⟪N (p.1 0,p.1 1),p.2⟫ := by
  have hit : F.run z (p.1 2) (F.fromWall z K p) = (K (p.1 0,p.1 1),p.2) := by
    simpa [ModalFlow.fromWall] using F.inverse z (-(p.1 2)) (K (p.1 0,p.1 1),p.2)
  have dp := (F.path z (F.fromWall z K p) h).position (p.1 2) ⟨hp.2.1.1.le,hp.2.1.2⟩
  rw [hit] at dp
  obtain ⟨g,b,pb,dg,zero,side⟩ := a.local_eq _ hp.1
  exact outward_at hp.2.1.1 dp hp.2.2 pb (by rw [hit]; exact dg)
    (by rw [hit]; exact zero) (by rw [hit]; exact side)

/-- Integration of an arbitrary nonnegative launch density over all lost
launches. Tangencies have zero flux and require no removal in this formula. -/
theorem ModalFlow.lost_integral (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) (a : w.Outward N J) (h : ℝ) (g : PhasePoint → ENNReal) :
    ∫⁻ x in F.lost z U h, g x ∂((volume : Measure Space).prod volume) =
      ∫⁻ p in F.exitPiece z U K A h,
        ENNReal.ofReal (J (p.1 0,p.1 1) * ⟪N (p.1 0,p.1 1),p.2⟫) *
          g (F.fromWall z K p) ∂((volume : Measure Space).prod volume) := by
  have ms := F.exit_measurable z w h
  rw [← F.exit_image z w h,(F.exit_first z w h).change c s w.dk ms]
  apply setLIntegral_congr_fun ms
  intro p hp
  obtain ⟨σ,e,or⟩ := a.orientation _ hp.1
  dsimp only
  rw [or,real_inner_smul_left,abs_mul,e,abs_of_nonneg (a.outgoing hp)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
