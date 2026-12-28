/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighNear

/-! # Extraction at a fixed pair of limiting sides -/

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

namespace SheetRun

/-- The side limits need not meet a sheet. Both forms of a constant
launch, including a center escaping to spatial infinity, enter the same
flat comparison. For a sheet the comparison width is chosen only after
the limiting center displacement is known. -/
theorem high_sides
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (mem : MemLp H 2 volume) (ch : Continuous H)
    (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (fl : L ≤ F)
    (s₀ : Settings (Sensors.radial _ pN F hi) P M P' L c)
    (cx : (inventory x).Cover M P') (cy : (inventory y).Cover M P')
    (short : τ ∈ Ioo 0 S) (ten : τ ≤ 10) (cap : referenceCap e M P' D 10 P ≤ L)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I)
    (right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (hm : 0 < M) (hp : max 215000 Transfer.Sensors.reach ≤ P')
    (trace : TraceBound v H i o Ψ D)
    (far : Tendsto H (cocompact Space) (𝓝 0))
    {Y₀ : Space → MaxwellGroup.Fiber} {H₀ : Space}
    (pattern : (∃ q w, Tendsto (reference (Λ ∘ z) (b ∘ z)) atTop (𝓝 q) ∧
        Pattern i o Ψ q w I O ∧ Y₀ = launchProfile v H q I O ∧ H₀ = H q) ∨
       (Tendsto (fun n => ‖reference Λ b (z n)‖) atTop atTop ∧
        I = ∅ ∧ O = ∅ ∧ Y₀ = 0 ∧ H₀ = 0))
    (dyn : Pulse.LocalDynamics (Sensors.radial _ pN F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I O) Y₀ (fun _ => H₀))
    (wave : ∀ t ∈ Ico 0 S, ∀ b' R',
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b' (R'+1+t) → V y = Y₀ y) ∧
          Tendsto (fun n => localization b' (R'+1+t)
            (MaxwellGroup.Kernel.moved (-b (z n)) (r (z n)).u₀)) atTop
            (𝓝 (localization b' (R'+1+t) V)) ∧
          Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            b z b' R' t V (Pulse.sourceMoment masses (charges e) L g)) (J : ℝ) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∀ Pcut ≥ referenceCap e M P' D 10 P,
      High τ L Pcut (closedBall 0 J) (fun n => (r n).time) G b z ι := by
  obtain ⟨ct,pr,sg⟩ := cube_rates pos law L
  by_cases flat : (I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅)
  · have time : τ ∈ Ico 0 S := ⟨short.1.le,short.2⟩
    have l : 0 ≤ L := (referenceCap_pos ..).le.trans cap
    have cv := FlatRun.physical wall large pl unit lim small mem ch far
      sample left right flat pattern initial wave s₀ cx cy _ time ten
    exact ⟨id,strictMono_id,fun _ h => cv.high bd wall pt ql sg large unit small sample
      time l s₀ cx cy ten ((referenceCap_lt ..).le.trans h) J⟩
  rcases pattern with ⟨q,w,arrival,pat,rfl,rfl⟩|⟨_,a,b,_,_⟩
  · have pz : 0 ≤ halfWidth τ J w :=
      (show 0 ≤ 2*τ+2 by linarith [short.1]).trans (halfWidth_large τ J w)
    obtain no|⟨c₀,B,l,r₀,u,ref,pair⟩ := pattern_seeds wall trace r s₀ cx cy hm hp pz
      short.1 ten cap ct pr sg pat
    · exact (flat no).elim
    exact ref.high bd wall pt ql large pl unit lim small dl mem ch pos law fl
      s₀ cx cy short ten cap sample left right initial arrival wave dyn pair J rfl
  exact (flat ⟨Or.inr a,Or.inr b⟩).elim

end SheetRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
