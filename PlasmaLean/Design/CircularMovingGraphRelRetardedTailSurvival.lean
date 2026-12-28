/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailEnvelope

/-! # Exclusion of contact with the three-dimensional momentum stop -/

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
      (Λ n) (k n) h (δ n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}

open SheetRun

open Pulse.Retarded Pulse.Retarded.Tail


theorem Prior.full {X : ℝ} {amp : ℕ → ℝ} (prior : Prior v H x y e T p P P₀ R N Q L s h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (thin : ∀ n, ε n ≤ 1) (small : ∀ n, 0 < δ n) (dl : Tendsto δ atTop (𝓝 0))
    (decay : Tendsto amp atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (r n).time = T ∧
      Mild.envelope Q (charges e) (k n) (r n).pos.le (prefixHistory (r n).le (r n).u)
        (r n).time < L := by
  obtain ⟨J,t₀,_,p₀,_,life⟩ := StoppedRun.lifetime bd wall pt ql h sg P N e
  have hit (n : ℕ) := (r n).stop.endpoint
  by_contra bad
  obtain ⟨φ,d,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨S,pS,z,u,limit⟩ := isCompact_Icc.tendsto_subseq
    (fun j => show (r (φ j)).time ∈ Icc 0 T from ⟨(r _).pos.le,(r _).le⟩)
  let g := φ ∘ z
  have m := (d.comp u).tendsto_atTop
  have v : Tendsto (fun j => (r (g j)).time) atTop (𝓝 S) := limit
  have late := (large.comp m).eventually life
  have pos : 0 < S := by
    refine p₀.trans_le (ge_of_tendsto v ?_)
    filter_upwards [late] with n hn
    exact (hn (unit _) (small _) (r _)).1
  have reach (t : ℝ) (a : t < S) : ∀ᶠ n in atTop, t ≤ (r (g n)).time :=
    (v.eventually (lt_mem_nhds a)).mono fun _ ht => ht.le
  have early := prior (amp:=amp ∘ g) (Λ:=Λ ∘ g) (k:=k ∘ g) (δ:=δ ∘ g) (ε:=ε ∘ g) (fun j => r (g j))
    (large.comp m) (fun n => pl _) (fun n => unit _) (lim.comp m) (fun n => thin _)
    (fun n => small _) (dl.comp m) (decay.comp m) S pS.2 reach
  let B := ‖charges e‖ * X
  let C := ‖charges e‖ * J
  have f (τ : ℝ) (a : τ ∈ Ioo 0 S) : L ≤ Q + τ*B + (S-τ)*C := by
    refine ge_of_tendsto (((v.sub_const τ).mul_const C).const_add (Q+τ*B)) ?_
    filter_upwards [late,reach τ a.2,early τ a] with n hn le init
    have last := (hit (g n)).resolve_right (fail (z n))
    exact last.ge.trans ((r (g n)).envelope_split a.1.le le init
      (hn (unit _) (small _) (r _)).2)
  have l : Tendsto (fun τ => Q + τ*B + (S-τ)*C) (𝓝[<] S) (𝓝 (Q+S*B)) := by
    simpa using (show Continuous (fun τ => Q + τ*B + (S-τ)*C) by
      fun_prop).continuousWithinAt (s := Iio S) (x := S) |>.tendsto
  have stop := ge_of_tendsto l (eventually_of_mem (Ioo_mem_nhdsLT pos) f)
  exact slack.not_ge (stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right pS.2
    (mul_nonneg (norm_nonneg _) px)) _))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
