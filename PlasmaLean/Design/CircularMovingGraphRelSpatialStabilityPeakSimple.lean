/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSheet

/-! # A flat local limit with the physical momentum cutoff -/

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

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}

variable {Y : Pulse.Exterior.Profile} {Y' : ℝ → Cell} {Q₀ : MaxwellGroup.Fiber} {H₀ : Space}


def simple (q : Values) (U : ℝ → Cell) (z : Spacetime) : Frame :=
  (Pulse.Transport.electric q,Pulse.Transport.magnetic q,U z.fst)

def lift (Y : Pulse.Exterior.Profile) (i : Fin 6) (z : Spacetime) (p : Space) :=
  Y i (z.fst,p)

theorem simple_limit (ref : ReferenceCell a s P τ L Y Y')
    (pack : ∀ t ∈ Icc 0 τ, ∀ p, value Y t p ∈ Icc 0 M ∧
      (p.2 ∉ closedBall 0 P' → value Y t p = 0))
    {q : Values} (neutral : Pulse.Transport.electric q = 0) (pb : 0 ≤ β)
    (low : P' ≤ U₀) :
    FrameLimit τ U₀ β (simple q Y') (lift Y) := by
  have av : ∀ᵐ z ∂region₀ τ, ∀ i, ∀ᵐ p, Y' z.fst (i,p) = lift Y i z p := by
    filter_upwards [ae_restrict_mem (screen_meas τ)] with z hz i
    exact species_ae (ref.agrees _ (Ioo_subset_Icc_self hz.1)) i
  have j : AEStronglyMeasurable (fun z : Spacetime => Y' z.fst) (region₀ τ) :=
    RegionalLimit.of_joint (f:=lift Y)
      (fun i => ((ref.smooth i).continuous.comp
        (show Continuous (fun z : Spacetime × Space => (z.1.fst,z.2)) by fun_prop)).measurable)
      (ae_all_iff.mp av)
  have box : ∀ᵐ z ∂region₀ τ, (∀ᵐ p ∂Species.μ, Y' z.fst p ∈ Icc 0 M) ∧
      confined U₀ (Y' z.fst) := by
    filter_upwards [ae_restrict_mem (screen_meas τ)] with z hz
    have h := Ioo_subset_Icc_self hz.1
    rw [confined,← eventually_and]
    filter_upwards [ref.agrees _ h] with p e
    rw [e]
    exact ⟨(pack _ h p).1,fun g => (pack _ h p).2 (fun d => g
      (closedBall_subset_closedBall low d))⟩
  refine ⟨?_,ae_of_all _ (fun _ => by simpa only [simple,neutral,norm_zero] using pb),
    box.mono (fun _ w => w.2),?_⟩
  · have k : Integrable (fun z : Spacetime => Y' z.fst) (region₀ τ) := by
      apply Integrable.of_bound j (countCeiling U₀ M)
      filter_upwards [box] with z h
      rw [L1.norm_eq_integral_norm]
      exact count_bound h.1 h.2
    exact (integrable_const _).prodMk ((integrable_const _).prodMk k)
  filter_upwards [av] with z h i
  exact (h i).mono (fun _ l => l.symm)

theorem target_pack (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (length : τ ≤ 10) (pos : 0 ≤ M) (I O : Set Space) :
    ∀ t ∈ Icc 0 τ, ∀ p, value (FlatRun.target (inventory x) (inventory y) I O) t p ∈ Icc 0 M ∧
      (p.2 ∉ closedBall 0 P' → value (FlatRun.target (inventory x) (inventory y) I O) t p = 0) := by
  intro t ht p
  have h := Icc_subset_Icc_right length ht
  unfold FlatRun.target
  split_ifs
  · exact ⟨cx.density _ h p,cx.support _ h p⟩
  · exact ⟨cy.density _ h p,cy.support _ h p⟩
  exact ⟨⟨le_rfl,pos⟩,fun _ => rfl⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
