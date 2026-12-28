/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCover
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Observation data shared by the two physical sheets -/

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

structure Data
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (c₀ : Coordinates) (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (I O : Set Space) (y₀ a₀ : Space) (R' T' : ℝ)
    (E : Spacetime → Values) (m : Fin 6 → Spacetime → Space → ℝ) where
  ε : ℕ → ℝ
  large : Tendsto Λ atTop atTop
  pl : ∀ n, 0 < Λ n
  unit : ∀ n, (k n).UnitAt (ε n)
  pos : ∀ n, 0 < ε n
  lim : Tendsto ε atTop (𝓝 0)
  small : ∀ n, 0 < δ n
  b : ℕ → Space
  z : ℕ → ℕ
  F : Fin 6 → ℕ → Spacetime → Space → ℝ
  g : Fin 6 → Spacetime → Space → ℝ
  S : ℝ
  C : ℝ
  sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g
  time : T' < S
  ten : T' ≤ τ
  le : T' ≤ T
  u₀ : MaxwellGroup.State
  j₀ : ℝ → Space → Fiber
  G : ℝ → MaxwellGroup.State
  resp : Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
    b z a₀ R' T' u₀ j₀
  mat : ∀ᵐ t ∂volume.restrict (Ioc 0 T'), ⇑(G t) =ᵐ[volume]
    (ball a₀ (R'+1+T'+1)).indicator (j₀ t)
  meas : Measurable E
  field : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ∀ᵐ w ∂volume.restrict (ball a₀ R'),
      E (WithLp.toLp 2 (t,w)) = pair (forced u₀ (fun s => -G s) t) (fun _ => H y₀) w
  launch : ∀ᵐ w, w ∈ ball a₀ R' → u₀ w = launchProfile v H y₀ I O w
  left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I
  right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O
  initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
    ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
      atTop (𝓝 0)
  ι : ℕ → ℕ
  mono : StrictMono ι
  bound : ∀ i, Pulse.LimitBox (|C|+|s.v.M|+|u.C|) (m i)
  weak : ∀ i, Weak (Pulse.Discrepancy.phase S L)
    (fun n w => |aligned (fun n => (r n).time) F b z i (ι n) w.1 w.2 -
      c₀.phase u i w.1 w.2|) (Function.uncurry (m i))

variable {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {E : Spacetime → Values} {m : Fin 6 → Spacetime → Space → ℝ}

open scoped Classical in
def step (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (y₀ : Space)
    (I O : Set Space) (w : Space) :=
  if w ∈ I then v.F y₀ - H y₀ else if w ∈ O then v.G y₀ - H y₀ else v.correction.Y y₀

theorem Data.local_patch (d : Data r c₀ u I O y₀ a₀ R' T' E m)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (matchB : ∀ w ∈ ball a₀ R', B (c₀.axial w) = c₀.O (step v H y₀ I O w + H y₀))
    {b : Space} {t h J : ℝ} (pt : 0 < t) (ht : t < T') (ph : 0 < h)
    (sub : ball b h ⊆ ball a₀ R') (size : h+t < J)
    (si : LocalSide I b J) (so : LocalSide O b J)
    {Y : Pulse.Exterior.Profile} {Y' : ℝ → Cell} (ref : ReferenceCell a s P t L Y Y')
    (start : ∀ w : Species.Phase, w.1 ∈ ball b J → particles x y 1 I O w = value Y 0 w.2)
    (quiet : Quiet c₀ u b h t Y') :
    Unchanged t b h L (fieldGap c₀ u E) (fun i => Function.uncurry (m i)) := by
  obtain ⟨j',a,b'⟩ := exists_between size
  have f := d.sample.mono.tendsto_atTop
  have clear := fixed_clear wall (d.large.comp f) (fun n => d.pl (d.z n)) d.left d.right
    si so b' (d.lim.comp f)
  have init := initial_agreement (d.initial b j') (Y:=Y)
    (fun w hw => start w (ball_subset_ball b'.le hw))
  have hit := f.eventually (d.sample.reach t (ht.trans d.time))
  obtain ⟨wave,z,l,cost⟩ := StoppedRun.frozen_wave r d.resp d.mat sub ht.le ref
    pt.le (ht.le.trans d.le) hit a ph.le d.unit d.pos d.lim d.small clear init d.sample.mono
  constructor
  · apply quiet_gap c₀ u quiet d.meas (V:=d.u₀) (G:=d.G) (B:=fun _ => H y₀) _ wave
    · apply launch_eq c₀ (F:=step v H y₀ I O) _ (fun w hw => matchB w (sub hw))
      filter_upwards [ae_restrict_of_ae d.launch,ae_restrict_mem measurableSet_ball] with w j hw
      exact j (sub hw)
    exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.le) le_rfl) d.field)
      fun _ e => ae_mono (Measure.restrict_mono sub le_rfl) e
  intro i
  exact sample_zero d.sample i (ht.trans d.time) d.mono
    (fun n t j => Pulse.Sample.initial_square ((r n).pulse.evolution.box t j))
    ref.mem ref.agrees (quiet_phase c₀ u quiet ref.agrees ref.radial i)
    (c₀.limit_box u i) (d.bound i) (d.weak i) l cost

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
