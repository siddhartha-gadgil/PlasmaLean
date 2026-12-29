/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftSlide

/-! # Smooth initial data and plateaus for a translating layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

def ramp (φ : Space → ℝ) (c : Space) (x : Space) :=
  smoothTransition (3*φ x-1) • c

theorem ramp_smooth (h : ContDiff ℝ ∞ φ) (c : Space) : ContDiff ℝ ∞ (ramp φ c) :=
  ((smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul h).sub contDiff_const)).smul contDiff_const

theorem ramp_norm (φ : Space → ℝ) (c x : Space) : ‖ramp φ c x‖ ≤ ‖c‖ := by
  rw [ramp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)

theorem ramp_low (a : φ x < 1/3) (c : Space) : ramp φ c x = 0 := by
  rw [ramp,smoothTransition.zero_of_nonpos (by linarith),zero_smul]

theorem ramp_high (a : 2/3 < φ x) (c : Space) : ramp φ c x = c := by
  rw [ramp,smoothTransition.one_of_one_le (by linarith),one_smul]

theorem band_open (h : ContDiff ℝ ∞ φ) (a b : ℝ) : IsOpen (band φ a b) :=
  isOpen_Ioo.preimage h.continuous

theorem band_compact (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ)
    {a : ℝ} (p : 0 < a) (b : ℝ) : IsCompact {x | φ x ∈ Icc a b} := by
  apply ks.isCompact.of_isClosed_subset (isClosed_Icc.preimage h.continuous)
  intro x hx
  exact subset_tsupport φ (show φ x ≠ 0 from (p.trans_le hx.1).ne')

/-- An auxiliary cutoff identically one near K, supported entirely
inside the region where the original magnetic field is regular. -/
theorem cutoff_exists (k : IsCompact K) (o : IsOpen Ω) (s : K ⊆ Ω) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ,p,e⟩ := k.exists_cthickening_subset_open o s
  obtain ⟨χ,c,_,u,b⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) K)
  have j : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [u]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  refine ⟨χ,c,k.cthickening.of_isClosed_subset (isClosed_tsupport χ) j,j.trans e,?_⟩
  intro x hx
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (half_pos p) _ hx)]
    with y hy
  exact (b y).mp (thickening_subset_cthickening _ _ hy)

def data (χ φ : Space → ℝ) (c : Space) (B : Space → Space) : Profile MHD.Index :=
  χ • MHD.launch (ramp φ c) B

theorem data_eq (a : χ x = 1) (φ : Space → ℝ) (c : Space) (B : Space → Space) :
    data χ φ c B x = MHD.pack 1 (ramp φ c x) (B x) := by
  change χ x • MHD.launch _ _ x = _
  rw [a,one_smul]
  rfl

theorem data_smooth (h : ContDiff ℝ ∞ φ) (o : IsOpen Ω) (s : Side Ω B)
    (a : ContDiff ℝ ∞ χ) (m : tsupport χ ⊆ Ω) (c : Space) :
    ContDiff ℝ ∞ (data χ φ c B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases l : x ∈ tsupport χ
  · exact a.contDiffAt.smul (MHD.launch_regular (ramp_smooth h c).contDiffAt
      (MHD.side_analytic o s (m l)).contDiffAt)
  apply (contDiffAt_const (c := (0 : MHD.State))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp l] with y hy
  change χ y • MHD.launch _ _ y = 0
  rw [show χ y = 0 from hy,zero_smul]

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
