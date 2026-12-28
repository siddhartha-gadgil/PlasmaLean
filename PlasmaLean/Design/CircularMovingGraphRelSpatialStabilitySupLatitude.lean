/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupArea

/-! # One tolerance for all admissible survey shapes -/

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


/-- Uniform agreement on every large cut and every annulus of every survey.
The cut boundaries may approach each other and have no common tube estimate. -/
theorem any_latitude {C₀ : ℝ} (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (cfg : Settings s P P.A P₀ L c)
    (shared : Mild.Column.Shared x y P.A P₀) (pl : Q ≤ L)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate)
    (hn : 0 ≤ N) (e : ℝ) (F D : ℝ)
    (inner : (core v.R v.z).Nonempty) (ba : closure B ⊆ core v.R v.z) (pd : 0 < d) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {R tol : ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {f : ℝ → Space → Cell}, Traced r f → tol ∈ Icc (0:ℝ) σ →
      ∀ {q : Survey v W B d D Λ},
      (∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y f t) q.E) → ∃ δ, Latitude q x y f F δ := by
  obtain ⟨δ₀,a⟩ := allowance F
  let δ := δ₀/4
  have pa : 0 < δ := div_pos a.pos (by norm_num)
  obtain ⟨σ,M₀,pσ,w⟩ := any_detector bd wall ch cfg shared pl h sg hn e pa
  obtain ⟨g,z⟩ := Burn.Operating.matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    inner (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have i := g.inner
  have l := g.outer
  rw [z.total] at p
  rw [z.fraction] at i l
  have k := Cuts.resolved (B:=B) (C:=D) (W:=W) (regular_core v.dom.inner v.dom.ci)
    (regular_core v.dom.outer v.dom.co) (by simpa using (lt_div_iff₀ p).mp i)
    ((div_lt_one p).mp l) pd 0
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨σ,pσ,?_⟩
  filter_upwards [w,scale.eventually (eventually_ge_atTop 1),
    scale.eventually k,resolvable inner M₀ pa,fits_resolution inner] with Λ w ps s cost fit
  intro R tol pt r f tr lt q j
  have g := w r tr lt
  have m₀ := Ioc_subset_Icc_self (resolution_mem ps)
  have w₀ : resolutionCut Λ ≤ q.tested.cuts.geometry.θ := by
    have c := (q.buffer ps fit).trans (preimage_mono (subset_closure.trans ba))
    have w := measureReal_mono c q.tested.cuts.reg_A.bd.measure_lt_top.ne (μ:=volume)
    rw [q.tested.cuts.size _ m₀] at w
    exact (le_div_iff₀ (show 0 < volume.real q.E from q.tested.cuts.geometry.pos)).mpr w
  refine ⟨δ,ps,?_,fit,w₀,fun q' => (s _ _ q'.tested).2.1,
    fun q' => (s _ _ q'.tested).2.2.1,j,?_,?_⟩
  · rwa [show 4*δ = δ₀ by unfold δ; ring]
  · intro z hz w t ht
    have k := Ioc_subset_Icc_self hz
    have v := q.tested.cuts.reg _ k
    have sub := q.tested.cuts.sub_E k
    have l := mul_le_mul_of_nonneg_right w (show 0 ≤ volume.real q.E from measureReal_nonneg)
    rw [← q.tested.cuts.size z k] at l
    obtain ⟨r,s⟩ := cost q sub l
    exact (g t ht v.op.measurableSet v.bd ((j _ ht).mono_set sub)).trans
      (by linarith only [r,s])
  intro z hz t ht
  obtain ⟨md,sub,_⟩ := q.band_data ps hz
  obtain ⟨r,s⟩ := cost q sub (annulus_volume q.tested.cuts ps hz)
  exact (g t ht md (q.tested.cuts.reg_E.bd.subset sub) ((j _ ht).mono_set sub)).trans
    (by linarith only [r,s])

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
