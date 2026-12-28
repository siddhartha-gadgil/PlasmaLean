/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSecants

/-! # Simultaneous spacetime and prescribed-time velocity limits for the measured pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Frame → Route (T j)}
variable {t : ℝ} {r : ℕ → ℝ}

structure Sampled (h : Space → ℝ)
    (a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j))
    (P : ∀ j, Measure (Route (T j))) (t : ℝ) (f : ∀ j, Frame → Route (T j))
    (r : ℕ → ℝ) : Prop extends Timed h a P t f r where
  intervals : ∃ s u, Spans t r s u
  velocities : ∀ᵐ z ∂frame D y i h t, ∀ s u, Spans t r s u →
    Tendsto (fun j => chord (f j z) (s j) (u j)) atTop (𝓝 (transportVelocity z.1.2))
  distribution : ∀ s u, Spans t r s u → ∀ F : Space × Space → ℝ, Measurable F →
    (∃ B, ∀ p, |F p| ≤ B) → (∀ x, Continuous (fun v => F (x,v))) →
    Tendsto (fun j => ∫ p, F p ∂chordLaw (P j) t (s j) (u j)) atTop
      (𝓝 (∫ p, F p ∂velocityLaw D y i h t))

theorem Timed.sampled (w : Timed h a P t f r) (k : Tendsto d atTop (𝓝 0)) :
    Sampled h a P t f r := by
  refine ⟨w,w.spans,w.secants k,?_⟩
  rintro s u l F m ⟨_,b⟩ c
  exact w.converges k l m b c

end Gross.Splice

namespace Device
open Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}

theorem Record.sampled_limit (rec : d.Record p o draw E₀ B₀ Z F r)
    {δ : ℕ → ℝ} (k : ∀ j, 0 < δ j) (b : Tendsto δ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset Space, (∀ j, Cover (S j) (δ j)) ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ (a : ∀ j, ∀ v : S j, Segments p.E r.system i
            (Gross.Windows.weight (k j) i (S j) h v) v (δ j)) (P : ∀ j, Measure (Route (S j)))
            (f : ∀ j, Sample → Route (S j)),
          Refinement h a P f ∧
          Tendsto (fun j => pathAction (P j)) atTop (𝓝 (Gross.Windows.microscopic p.E r.system i h)) ∧
          Tendsto (fun j => ∫ z, Gross.Splice.error z^2 ∂comparison (a j) (P j)) atTop (𝓝 0) ∧
          ∀ t ∈ I, ∃ (u : ∀ j, Frame → Route (S j)) (v : ℕ → ℝ), Sampled h a P t u v := by
  obtain ⟨S,c,w⟩ := rec.pinned_limit k b
  refine ⟨S,c,?_⟩
  intro i h m n
  obtain ⟨a,P,f,q,z,v,_⟩ := w i h m n
  refine ⟨a,P,f,q,z,v,?_⟩
  intro t ht
  obtain ⟨u,l,j⟩ := timed c (fun j => (q.laws j).histories) ht
  exact ⟨u,l,j.sampled b⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
