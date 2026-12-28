/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatBox
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetFamily
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatBulk
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchBudget
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPatch
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldRun

/-! # Translated bulk convergence for homogeneous initial cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace FlatRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {p₁' : Inventory x} {p₂' : Inventory y}


open Pulse.Discrepancy.Rays

open SheetRun Pulse.Discrepancy.Flat
variable {b : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : SpaceSlots}
    {Y : Pulse.Exterior.Profile} {Y' : ℝ → Cell} {H₀ : Space} {Q₀ : MaxwellGroup.Fiber}

open scoped Classical

def target (p₁' : Inventory x) (p₂' : Inventory y) (I O : Set Space) :=
  if I = univ then p₁'.profile else if O = univ then p₂'.profile else 0

theorem Input.cases (d : Input r b z F S C g I O Q₀ H₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (time : τ ∈ Ico 0 S)
    (flat : (I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅))
    (length : τ ≤ 10) (s₀ : Settings s P M P' L c) (cx : p₁'.Cover M P') (cy : p₂'.Cover M P') :
    Converges r b z F (target p₁' p₂' I O) Q₀ H₀ τ := by
  rcases flat_sides (v:=v) d.left d.right flat with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [target,ite_true]
    apply d.converges wall large pl unit lim small time flat (s₀.ref cx length)
    intro z
    rw [particles,ite_eq_left (mem_univ _)]
    exact start_value p₁' _
  · simp only [target,Set.empty_ne_univ,ite_false,ite_true]
    apply d.converges wall large pl unit lim small time flat (s₀.ref cy length)
    intro z
    rw [particles,ite_eq_right (notMem_empty _),ite_eq_left (mem_univ _),one_mul]
    exact start_value p₂' _
  simp only [target,Set.empty_ne_univ,ite_false]
  exact d.converges wall large pl unit lim small time flat (ReferenceCell.vacuum (n:=0) (r 0)) fun z => by simp [particles,value]

theorem physical
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (mem : MemLp H 2 volume) (ch : Continuous H)
    (far : Tendsto H (cocompact Space) (𝓝 0))
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g)
    (left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I)
    (right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O)
    (flat : (I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅))
    {Y₀ : Space → MaxwellGroup.Fiber}
    (pattern : (∃ q w, Tendsto (reference (Λ ∘ z) (b ∘ z)) atTop (𝓝 q) ∧
        Pattern i o Ψ q w I O ∧ Y₀ = launchProfile v H q I O ∧ H₀ = H q) ∨
       (Tendsto (fun n => ‖reference Λ b (z n)‖) atTop atTop ∧
        I = ∅ ∧ O = ∅ ∧ Y₀ = 0 ∧ H₀ = 0))
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (wave : ∀ t ∈ Ico 0 S, ∀ b' R',
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b' (R'+1+t) → V y = Y₀ y) ∧
          Tendsto (fun n => localization b' (R'+1+t)
            (MaxwellGroup.Kernel.moved (-b (z n)) (r (z n)).u₀)) atTop
            (𝓝 (localization b' (R'+1+t) V)) ∧
          Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            b z b' R' t V (Pulse.sourceMoment masses (charges e) L g))
    (s₀ : Settings s P M P' L c) (cx : p₁'.Cover M P') (cy : p₂'.Cover M P') :
    ∀ t ∈ Ico 0 S, t ≤ 10 → Converges r b z F (target p₁' p₂' I O) (Y₀ 0) H₀ t := by
  have const : ∀ z, Y₀ z = Y₀ 0 := by
    rcases pattern with ⟨q,_,_,_,rfl,_⟩|⟨_,_,_,rfl,_⟩
    · rcases flat with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [launchProfile]
    exact fun _ => rfl
  have j : Input r b z F S C g I O (Y₀ 0) H₀ := by
    refine ⟨sample,left,right,initial,?_,?_⟩
    · intro t _ a d
      have reach := sample.mono.tendsto_atTop
      rcases pattern with ⟨q,_,arr,_,_,rfl⟩|⟨arr,_,_,_,rfl⟩
      · exact Background.translated (Λ:=Λ ∘ z) (k:=k ∘ z) (ε:=ε ∘ z)
          mem (large.comp reach) arr ch.continuousAt (fun n => unit (z n))
          (lim.comp reach) (fun n => (r (z n)).background) a d t
      exact Background.escaping (Λ:=Λ ∘ z) (k:=k ∘ z) (ε:=ε ∘ z)
        mem (large.comp reach) arr far (fun n => unit (z n))
        (lim.comp reach) (fun n => (r (z n)).background) a d t
    intro t ht a d
    obtain ⟨V,eq,_,resp⟩ := wave t ht a d
    exact ⟨V,eq.mono fun y h j => (h j).trans (const y),resp⟩
  exact fun _ ht ten => j.cases wall large pl unit lim small ht flat ten s₀ cx cy

end FlatRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
