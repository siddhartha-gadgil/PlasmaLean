/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupUniversal

/-! # Uniformity over an entire buffered anchor, including arbitrary smaller cuts -/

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


theorem sweep_cover {Y : Set Space} (d : Bornology.IsBounded Y) {p : Space → Prop}
    (u : ∀ z ∈ Y, ∀ᵐ w ∂volume.restrict (ball z SI.light), p w) :
    ∀ᵐ w ∂volume.restrict Y, p w := by
  have a : closure Y ⊆ ⋃ z ∈ Y, ball z SI.light := by
    intro x hx
    obtain ⟨z,hz,i⟩ := Metric.mem_closure_iff.mp hx SI.light Spatial.light_pos
    exact mem_iUnion₂.mpr ⟨z,hz,i⟩
  obtain ⟨F,f,h,s⟩ := d.isCompact_closure.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) a
  exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans s)
    ((ae_restrict_biUnion_iff _ h.countable _).mpr fun z hz => u z (f hz))

theorem Refines.refl (q : Survey v W B d D Λ) : Refines q q :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

variable {q' : Survey v W B d D Λ}

theorem Refines.performance (plan : Refines q q') (a₀ : Latitude q x y u F δ)
    {g : ℝ} (j : Allowance F g)
    (f : ∀ t ∈ Retain.I, ∀ z ∈ q.Z (resolutionCut Λ),
      ∀ᵐ w ∂volume.restrict (ball z SI.light), gap v Λ x y u t w ≤ g)
    {δ₀ : ℝ} (k : Small q x y u δ₀) (th : Spatial.Thermal σ a.p P u)
    (ha : a.Sharp) (b : σ.maxCount ≤ F) (p : tol ≤ 0.021)
    (h : Observed q'.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q'.k
      (SI.light*Λ) tol electric l') (powers : Powers q' x y l') : Successful q' x y ha l' := by
  obtain ⟨ξ,hξ,w⟩ := a₀.enlarge j
  have z := w.refined plan
  have all (y') (hy : y' ∈ Ioc (0:ℝ) 1) :
      Inventories q' l' (x.reference ha) (y.reference ha) y' := by
    apply (plan.small k).inventories h th ha hy
    rcases le_total (resolutionCut Λ) y' with e|e
    · exact z.2 y' hy e
    apply w.allow.approved hy
    intro t ht
    have l := Ioc_subset_Icc_self (resolution_mem w.large)
    have m := Ioc_subset_Icc_self hy
    have sub : q'.Z y' ⊆ q.Z (resolutionCut Λ) := by
      rw [← plan.above _ le_rfl]
      exact q'.tested.cuts.mono m l e
    have d := sweep_cover (q.tested.cuts.reg _ l).bd (f t ht)
    have i := (w.int t ht).mono_set (sub.trans (q.tested.cuts.sub_E l))
    have j : IntegrableOn (fun _ => 3*(4*ξ)) (q'.Z y') :=
      integrableOn_const (q'.tested.cuts.reg _ m).bd.measure_lt_top.ne
    refine (integral_mono_ae i j ?_).trans_eq ?_
    · exact (ae_restrict_of_ae_restrict_of_subset sub d).mono fun _ a =>
        a.trans (by linarith only [hξ,w.pos])
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have e := powers.errors (z.1.diagnostics th b h ha) all
  exact ⟨powers,fun _ ht => powers.reserve ha ht,e,
    inventories_transport h.ledger.toCutBalances all,h.performance p e⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
