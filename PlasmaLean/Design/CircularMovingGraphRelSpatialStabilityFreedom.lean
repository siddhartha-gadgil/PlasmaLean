/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLatitude

/-! # Choosing the perturbation radius before the scale and the measurements -/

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


/-- A stronger simultaneous estimate which keeps enough room for
all subsequent refinements of the innermost resolution cut. -/
theorem latitude {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (e N F D : ℝ) {J : ℝ} (pJ : 0 ≤ J)
    (inner : (core v.R v.z).Nonempty) (pm : 0 ≤ P.A+10*N)
    (ch : Continuous H) (b : Regular B) (ba : closure B ⊆ core v.R v.z) (pd : 0 < d) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {tol P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {f : ℝ → Space → Cell}, Traced r f → Sample.Singular L rate →
      tol ∈ Icc (0:ℝ) σ → Pair r (J*tol^2) →
      ∀ {q : Survey v W B d D Λ}, q.Sweeps →
      (∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y f t) q.E) → ∃ δ, Latitude q x y f F δ := by
  obtain ⟨C₀,m⟩ := swept_bands b ba
  obtain ⟨δ₀,a⟩ := allowance F
  let δ := δ₀/4
  have pa : 0 < δ := div_pos a.pos (by norm_num)
  obtain ⟨σ,M₀,pσ,_,w⟩ := variation_both bd cfg h e N pJ
    (le_max_left 0 (C₀+C₀)) pa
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
  filter_upwards [eventually_ge_atTop 15,scale.eventually (eventually_ge_atTop 1),
    scale.eventually k,resolvable inner M₀ pa,fits_resolution inner] with Λ pl ps s cost fit
  intro tol P₀ R Q rate pt r f tr sg lt pair q sweep j
  have g : Varies v x y f (max 0 (C₀+C₀)) Λ δ M₀ := w r tr pm ch sg pl lt pair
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
    have y := (m ps sweep _ k).1
    have v := q.tested.cuts.reg _ k
    have sub := q.tested.cuts.sub_E k
    have l := mul_le_mul_of_nonneg_right w (show 0 ≤ volume.real q.E from measureReal_nonneg)
    rw [← q.tested.cuts.size z k] at l
    obtain ⟨r,s⟩ := cost q sub l
    exact g.region (zero_lt_one.trans_le ps) pa v.op.measurableSet v.bd.measure_lt_top.ne
      (y.mono ((le_add_of_nonneg_right y.nonneg).trans (le_max_right ..))) ht
      ((j _ ht).mono_set sub) s r
  intro z hz t ht
  obtain ⟨md,sub,fd,_⟩ := q.band_data ps hz
  obtain ⟨r,s⟩ := cost q sub (annulus_volume q.tested.cuts ps hz)
  exact g.region (zero_lt_one.trans_le ps) pa md fd ((m ps sweep _ hz).2.mono (le_max_right ..))
    ht ((j _ ht).mono_set sub) s r

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
