/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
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

structure Input (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (b : ℕ → Space) (z : ℕ → ℕ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (S C : ℝ) (g : SpaceSlots) (I O : Set Space) (Q₀ : MaxwellGroup.Fiber) (H₀ : Space) : Prop where
  sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b s P F z g
  left : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.R v.z) I
  right : FixedSide (Λ ∘ z) (b ∘ z) (PhaseData.core v.S v.w) O
  initial : ∀ a J, Tendsto (fun n => ∫ w in ball a J ×ˢ univ,
    ‖(r (z n)).w (PlanarCap.shifted (b (z n)) w) - particles x y 1 I O w‖^2 ∂ν)
      atTop (𝓝 0)
  background : ∀ t ∈ Ico 0 S, ∀ a d,
    Background ((fun n => (r n).D) ∘ z) (b ∘ z) a d t (fun _ => H₀)
  response : ∀ t ∈ Ico 0 S, ∀ a d, ∃ V : MaxwellGroup.State,
    (∀ᵐ w, w ∈ ball a (d+1+t) → V w = Q₀) ∧
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        b z a d t V (Pulse.sourceMoment masses (charges e) L g)

structure Converges (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (b : ℕ → Space) (z : ℕ → ℕ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (Y : Pulse.Exterior.Profile) (Q₀ : MaxwellGroup.Fiber) (H₀ : Space) (τ : ℝ) : Prop where
  field : ∀ a d, 0 ≤ d → Tendsto (fun n => ∫ y in window τ a d,
    ‖signal r b z n y - (Q₀,H₀)‖) atTop (𝓝 0)
  strong : ∀ a d, 0 ≤ d → ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, phaseDistance (b (z n)) a d ((r (z n)).f t) Y t ≤ Z n
  phase : ∀ J : Set Space, IsCompact J → ∀ i,
    Bulk τ L J (diff (fun n => (r n).time) F b z Y i)

theorem Input.converges (j : Input r b z F S C g I O Q₀ H₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (large : Tendsto Λ atTop atTop) (pl : ∀ n, 0 < Λ n)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (time : τ ∈ Ico 0 S)
    (flat : (I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅))
    (ref : ReferenceCell a s P τ L Y Y')
    (start : ∀ w, particles x y 1 I O w = value Y 0 w.2) :
    Converges r b z F Y Q₀ H₀ τ := by
  have reach := j.sample.mono.tendsto_atTop
  have hit := reach.eventually (j.sample.reach τ time.2)
  obtain ⟨n,hn⟩ := hit.exists
  have localSide (I : Set Space) (f : I = univ ∨ I = ∅) (a : Space) (d : ℝ) :
      LocalSide I a d := by
    rcases f with rfl|rfl
    · exact Or.inl (subset_univ _)
    · exact Or.inr (disjoint_empty _)
  have both (a : Space) (d : ℝ) (pd : 0 ≤ d) :
      Tendsto (fun n => ∫ y in window τ a d, ‖signal r b z n y - (Q₀,H₀)‖) atTop (𝓝 0) ∧
      ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
        phaseDistance (b (z n)) a d ((r (z n)).f t) Y t ≤ Z n := by
    let J := d+τ+1
    have clear := fixed_clear wall (large.comp reach) (fun n => pl (z n)) j.left j.right
      (localSide I flat.1 a (J+1)) (localSide O flat.2 a (J+1)) (lt_add_one J) (lim.comp reach)
    have init := initial_agreement (j.initial a J) (Y:=Y) (fun w _ => start w)
    obtain ⟨u₀,launch,resp⟩ := j.response τ time a d
    obtain ⟨G,_,mat,E,me,_,field,conv⟩ := field_limit (D:=fun n => (r n).D)
      (j.background τ time a d) resp
    obtain ⟨wave,strong⟩ := StoppedRun.frozen_wave r resp mat (Subset.refl _) le_rfl ref
      time.1 (hn.trans (r (z n)).le) hit (lt_add_one _) pd unit
      (fun n => positive_width (unit n)) lim small clear init j.sample.mono
    have eq : ∀ᵐ y ∂volume.restrict (window τ a d), E y = (Q₀,H₀) := by
      have mp := window_preserves (A:=τ) (b:=a) (r:=d)
      rw [← mp.map_eq,ae_map_iff mp.measurable.aemeasurable (measurableSet_eq_fun me measurable_const)]
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (me.comp mp.measurable) measurable_const)).mpr
      filter_upwards [field,ae_restrict_mem measurableSet_Ioo] with t h ht
      filter_upwards [h,wave t (Ioo_subset_Icc_self ht),ae_restrict_of_ae launch,
        ae_restrict_mem measurableSet_ball] with x hx y ex jx
      change E (WithLp.toLp 2 (t,x)) = _
      rw [hx,Pulse.Transport.pair,y,ex (ball_subset_ball (by linarith [time.1]) jx)]
    refine ⟨conv.congr fun n => integral_congr_ae ?_,strong⟩
    filter_upwards [eq] with x hx
    rw [hx]; rfl
  refine ⟨fun a d p => (both a d p).1,fun a d p => (both a d p).2,?_⟩
  intro J cp i
  obtain ⟨d,h⟩ := cp.isBounded.subset_ball (0:Space)
  obtain ⟨Z,zero,cost⟩ := (both 0 |d| (abs_nonneg d)).2
  exact bulk j.sample i time.2 (h.trans (ball_subset_ball (le_abs_self _)))
    (fun n t j => Pulse.Sample.initial_square ((r n).pulse.evolution.box t j)) ref zero cost

end FlatRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
