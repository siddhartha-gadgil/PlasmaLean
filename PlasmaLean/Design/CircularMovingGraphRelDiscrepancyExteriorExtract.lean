/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorBlowup
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Exterior identification along the common translated extraction -/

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

variable {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z : ℕ → ℕ} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ}

theorem positive_width {k : MaxwellGroup.Kernel} {ε : ℝ} (unit : k.UnitAt ε) : 0 < ε := by
  by_contra! h
  have e : k.f = 0 := funext fun x => unit.radius x (h.trans (norm_nonneg _))
  have a := unit.mass
  simp [e] at a

theorem extract
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n)
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g)
    (left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I)
    (right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O)
    (initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
        atTop (𝓝 0))
    (clear : ∀ a₀ R' T' E m, Data r c₀ u I O y₀ a₀ R' T' E m →
      Vanishes c₀ u a₀ R' T' E m) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ m : Fin 6 → Spacetime → Space → ℝ,
    (∀ i, Pulse.LimitBox (|C|+|s.v.M|+|u.C|) (m i) ∧
      (∀ x v, v ∉ closedBall 0 L → m i x v = 0) ∧
      (∀ᵐ y ∂Pulse.Discrepancy.phase S L, |g i y.1 y.2-c₀.phase u i y.1 y.2| ≤ m i y.1 y.2) ∧
      Weak (Pulse.Discrepancy.phase S L)
        (fun n y => |aligned (fun n => (r n).time) F b z i (ι n) y.1 y.2 -
          c₀.phase u i y.1 y.2|) (Function.uncurry (m i))) ∧
    ∀ t ∈ Ico 0 S, t ≤ τ → ∀ a₀ R' (u₀ : MaxwellGroup.State)
      (G : ℝ → MaxwellGroup.State) (E : Spacetime → Values),
      (∀ᵐ y, y ∈ ball a₀ (R'+1+t) → u₀ y = launchProfile v H y₀ I O y) →
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        b z a₀ R' t u₀ (Pulse.sourceMoment masses (charges e) L g) →
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), ⇑(G s) =ᵐ[volume]
        (ball a₀ (R'+1+t+1)).indicator (Pulse.sourceMoment masses (charges e) L g s)) →
      Measurable E →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ w ∂volume.restrict (ball a₀ R'),
        E (WithLp.toLp 2 (s,w)) = pair (forced u₀ (fun s => -G s) s) (fun _ => H y₀) w) →
      Vanishes c₀ u a₀ R' t E m := by
  obtain ⟨ι,hm,m,j⟩ := w.discrepancy (c₀.limit_box u)
  refine ⟨ι,hm,m,j,?_⟩
  intro t ht ten a₀ R' u₀ G E launch resp mat meas field
  obtain ⟨n,hn⟩ := (w.reach t ht.2).exists
  exact clear a₀ R' t E m ⟨ε,large,pl,unit,fun n => positive_width (unit n),lim,small,
    b,z,F,g,S,C,w,ht.2,ten,hn.trans (r n).le,u₀,_,G,resp,mat,meas,field,
    Filter.Eventually.mono launch (fun _ h y => h (ball_subset_ball (by linarith [ht.1]) y)),
    left,right,initial,ι,hm,fun i => (j i).1,fun i => (j i).2.2.2⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
