/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighColumn
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorBlowup

/-! # The near-interface branch of tail extraction -/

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

theorem cube_rates (pos : ∀ i, 0 ≤ α i) (law : rate = fun i s => α i/s^3) (L : ℝ) :
    (∀ i, ContinuousOn (rate i) (Ioi 0)) ∧ (∀ i, ∀ s > 0, 0 ≤ rate i s) ∧
      Pulse.Sample.Singular L rate := by
  rw [law]
  exact ⟨fun i => continuousOn_const.div (continuousOn_id.pow 3)
    (fun x hx => pow_ne_zero _ (ne_of_gt hx)),
    fun i _ p => div_nonneg (pos i) (pow_nonneg p.le _),
    fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (pos i)⟩⟩

theorem Ready.high (ref : Ready r y₀ w I O c₀ u)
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
    (arrival : Tendsto (reference (Λ ∘ z) (b ∘ z)) atTop (𝓝 y₀))
    (wave : ∀ t ∈ Ico 0 S, ∀ b' R',
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b' (R'+1+t) → V y = launchProfile v H y₀ I O y) ∧
          Tendsto (fun n => localization b' (R'+1+t)
            (MaxwellGroup.Kernel.moved (-b (z n)) (r (z n)).u₀)) atTop
            (𝓝 (localization b' (R'+1+t) V)) ∧
          Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            b z b' R' t V (Pulse.sourceMoment masses (charges e) L g))
    (dyn : Pulse.LocalDynamics (Sensors.radial _ pN F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I O) (launchProfile v H y₀ I O) (fun _ => H y₀))
    (pair : PressureStep x y l₀ r₀) (J : ℝ) (width : Z = halfWidth τ J w) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∀ Pcut ≥ referenceCap e M P' D 10 P,
      High τ L Pcut (closedBall 0 J) (fun n => (r n).time) G b z ι := by
  have length : 2*τ+2 ≤ Z := width.symm ▸ halfWidth_large τ J w
  have wid : ∀ a ∈ closedBall (0:Space) (J+τ), |c₀.axial a| + τ ≤ Z :=
    fun z hz => (halfWidth_covers ref.origin τ J z hz).trans_eq width.symm
  have time : τ ∈ Ico 0 S := ⟨short.1.le,short.2⟩
  have light : ∀ b' R', ∃ V : MaxwellGroup.State,
      (∀ᵐ y, y ∈ ball b' (R'+1+τ) → V y = launchProfile v H y₀ I O y) ∧
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        b z b' R' τ V (Pulse.sourceMoment masses (charges e) L g) := by
    intro b' R'
    obtain ⟨V,l,_,q⟩ := wave _ time b' R'
    exact ⟨V,l,q⟩
  have l : 0 ≤ L := (referenceCap_pos ..).le.trans cap
  obtain ⟨ι,mono,bulk⟩ := ref.observe bd wall pt ql u.sing large pl unit lim small dl mem
    ch.continuousAt arrival sample left right initial short.2 light pos law fl length dyn pair
    ten s₀.hc s₀.hq cx cy l s₀.hl
  exact ⟨ι,mono,fun _ hc => bulk.high_column sample bd wall pt ql u.sing large unit small
    mono time l ten wid hc⟩

end SheetRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
