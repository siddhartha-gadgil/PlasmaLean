/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPadding

/-! # One nested plan for all launches on the same vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


open Centers

/-- The survey is chosen along with a single observation centre.
All the relative volume tests in this definition are geometric. -/
structure Planned (q q' : Survey v W B d D Λ) (b : Space) : Prop where
  refines : Refines q q'
  inside : SI.light • b ∈ q.Z (resolutionCut Λ)
  layout : ∃ P, Layout (q.Z (resolutionCut Λ)) SI.light (SI.light • b) P ∧
    ∀ z ∈ Icc (0:ℝ) (resolutionCut Λ), P (q'.Z z)

/-- The anchor grows beyond any prescribed physical volume, even
though its fractional size tends to zero. -/
theorem planning (b : Regular B) (ba : closure B ⊆ core v.R v.z)
    (inner : (core v.R v.z).Nonempty) (A : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {q : Survey v W B d D Λ}, q.Sweeps →
      A < volume.real (q.Z (resolutionCut Λ)) ∧
      ∃ (q' : Survey v W B d D Λ) (b : Space), Planned q q' b := by
  obtain ⟨C,h⟩ := swept_bands b ba
  have p := Spatial.light_pos
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop p
  let K := C*(2*SI.light)
  filter_upwards [fits_resolution inner,scale.eventually (eventually_ge_atTop 1),
    scale.eventually (eventually_ge_atTop (2*SI.light)),
    resolvable inner (max K (|A|+1)) (by norm_num : (0:ℝ) < 1/2)]
    with Λ fit pl l cost q sw
  have m := Ioc_subset_Icc_self fit.1
  have n := q.tested.cuts
  have r := n.reg _ m
  have sub := q.buffer pl fit
  have pos := zero_lt_one.trans_le pl
  have w : resolutionCut Λ ≤ n.geometry.θ := by
    have j := measureReal_mono (sub.trans (preimage_mono (subset_closure.trans ba)))
      n.reg_A.bd.measure_lt_top.ne (μ:=volume)
    rw [n.size _ m] at j
    exact (le_div_iff₀ (show 0 < volume.real q.E from n.geometry.pos)).mpr j
  have c := (cost q (n.sub_E m) (n.size _ m).ge).1
  let D₀ := q.Z (resolutionCut Λ)
  have pp : 0 < volume.real D₀ := by
    rw [show D₀ = _ from rfl,n.size _ m]
    exact mul_pos fit.1.1 n.geometry.pos
  constructor
  · have j := mul_le_mul_of_nonneg_right (le_max_right K (|A|+1)) (sq_nonneg (SI.light*Λ))
    have g : 1 ≤ (SI.light*Λ)^2 := one_le_pow₀ pl
    linarith only [j,c,le_abs_self A,pp,mul_le_mul_of_nonneg_left g
      (show 0 ≤ |A|+1 by positivity)]
  have u : pulled (SI.light*Λ) D₀ ⊆ core v.S v.w := by
    have i : D₀ ⊆ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w :=
      sub.trans (preimage_mono (subset_closure.trans (ba.trans v.dom.nested)))
    rw [← pulled_back pos (core v.S v.w)]
    exact preimage_mono i
  have t := (h pl sw _ m).1
  rw [inter_eq_self_of_subset_left u] at t
  have sz := t.padding p (v.dom.co.isBounded.subset (u.trans subset_closure)) l
  rw [back_pulled pos] at sz
  have j : volume.real (cthickening SI.light (frontier D₀)) ≤ volume.real D₀ / 2 := by
    have g := mul_le_mul_of_nonneg_right (le_max_left K (|A|+1)) (sq_nonneg (SI.light*Λ))
    exact (sz.trans (g.trans c)).trans_eq (by ring)
  obtain ⟨b,P,a⟩ := Centers.layout r p pp j
    (r.bd.closure.subset frontier_subset_closure).cthickening.measure_lt_top.ne
    (fun b hb z hz => (Cuts.side hb.2 (by rw [dist_comm]; exact (mem_ball.mp hz).le)).mpr hb.1)
  obtain ⟨Z,k,hz,w⟩ := Balancing.replace_lower n fit.1 w sub a.chain
  let q' : Survey _ _ _ _ _ _ := ⟨q.E,Z,q.k,
    ⟨k,q.tested.volume_eq,q.tested.lower,q.tested.upper,q.tested.wall⟩,
    q.grid,q.compact,q.inside,q.meas⟩
  refine ⟨q',SI.light⁻¹ • b,⟨rfl,rfl,hz⟩,?_,P,?_,w⟩
  · rw [smul_inv_smul₀ p.ne']
    exact a.center
  rw [smul_inv_smul₀ p.ne']
  exact a

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
