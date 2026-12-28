/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorTube
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # One reaction constant across all transverse patches -/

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
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {E : Spacetime → Values} {m : Fin 6 → Spacetime → Space → ℝ}
    {J : Set Space} {α : Fin 6 → ℝ} {W₀ κ : ℝ} {q₀ : Fin 6 → ℝ × ℝ → Space → ℝ}


variable {m₀ : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ}

theorem across (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → rate i s = α i/s^3)
    (fl : L ≤ F) (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝[>] 0))
    (agree : Agreement c₀ x y l₀ r₀ Z I O) (cap : L ≤ 2*W₀)
    (length : τ+2 ≤ Z) (time : τ < S)
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (mono : StrictMono ι)
    (meas : ∀ i, Measurable (Function.uncurry (m i)))
    (weak : ∀ i, Weak (Pulse.Discrepancy.phase S L)
      (fun n y => |aligned (fun n => (r n).time) G b z i (ι n) y.1 y.2 -
        c₀.phase u i y.1 y.2|) (Function.uncurry (m i)))
    (patch : ∀ J : Set Space, IsCompact J → (∀ x ∈ J, |x 2| ≤ τ+2) →
      ∃ (a₀ : Space) (R' Y : ℝ) (E : Spacetime → Values),
        Rotate.physical c₀ J ⊆ ball a₀ R' ∧ Measurable E ∧ IntegrableOn E (window τ a₀ R') ∧
        Tendsto (fun n => ∫ y in window τ a₀ R', ‖observed k (fun n => (r n).pos.le)
          (fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).D) b z n y - E y‖)
          atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume.restrict (sectionSet τ (Rotate.physical c₀ J)), ‖E x‖ ≤ Y) ∧
        (∀ i, ∀ᵐ y ∂zone τ (Rotate.physical c₀ J) (2*W₀), m i y.1 y.2 = m₀ i (Rotate.change c₀ y)) ∧
        (∀ᵐ x ∂volume.restrict (sectionSet τ (Rotate.physical c₀ J)),
          fieldGap c₀ u E x = Wedge.Packet.gap f₁ (Rotate.point c₀ x))) :
    ∃ κ ≥ 0, Rotate.Across c₀ u W₀ κ m₀ f₁ := by
  obtain ⟨q,src⟩ := source_rep u.solution.bounds a.p
  obtain ⟨κ,hκ,cost⟩ := Comparison.price c₀ u w src
  refine ⟨κ,hκ,?_⟩
  intro J compact width
  obtain ⟨a₀,R',Y,E,sub,me,integ,conv,bd,hm,hf⟩ := patch J compact width
  have cp : IsCompact (Rotate.physical c₀ J) := (Rotate.position c₀).isCompact_preimage.mpr compact
  let V := observed k (fun n => (r n).pos.le) (fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).D) b z
  let origin := fun n => Comparison.start (b (z (ι n))) (r (z (ι n))).w
  have pref : Prefix c₀ u S τ C (2*W₀) (Rotate.physical c₀ J) (fun n => (r n).time)
      (fun n => (r n).f) b (Sensors.radial _ pN F hi) G z ι g q κ (δ ∘ z ∘ ι)
      (V ∘ ι) E origin (fun i => Function.uncurry (m i)) := by
    refine ⟨le_rfl,time,cap,w,src,cost,?_,mono,weak,?_⟩
    · refine dynamics_of_window cp sub ?_ h (fun _ => small _)
        (dl.comp (w.mono.tendsto_atTop.comp mono.tendsto_atTop))
        (fun n => observed_int (k:=k) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
          (a:=b) (z:=z) (u:=fun n => prefixHistory (r n).le (r n).u) (ι n))
        integ (conv.comp mono.tendsto_atTop)
      intro i
      refine ⟨α i,(h i).comp measurable_norm,fun x _ hx => ?_⟩
      dsimp only
      rw [law i _ (norm_pos_iff.mpr hx)]
      exact ⟨div_nonneg (pos i) (by positivity),le_rfl⟩
    exact mono.tendsto_atTop.eventually (StoppedRun.eventually_comparison r w small fl u.pt.le time)
  have ini : Matched c₀ u τ (Rotate.physical c₀ J) (2*W₀) origin :=
    matched_particles c₀ u x y
      (w:=fun n => (r (z (ι n))).w) (center:=fun n => b (z (ι n))) agree.1 agree.2.1
      (agree.2.2 (Rotate.physical c₀ J) fun w hw => (width (Rotate.position c₀ w) hw).trans length)
      (fun _ => ae_of_all _ fun _ _ => ae_of_all _ fun _ => rfl)
      (fun _ => (r _).prepared.1.box)
      (fun a b => (initial a b).comp mono.tendsto_atTop)
  exact ⟨E,_,pref.tube c₀ u pos law me bd ini meas hm hf⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
