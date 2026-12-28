/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinCommon

/-! # A fixed measured phase marginal and vanishing squared speed discrepancy -/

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
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

/-- Full histories coupled to measured species and momenta at each live instant. -/
structure Paired (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) : Prop extends Assembled h a P where
  atTime : ∀ t ∈ I, ∀ U : Set (Space × Mark), MeasurableSet U →
    (∫⁻ H in present first last t, kernel a (t,H) (Prod.mk (trace H t) ⁻¹' U) ∂P) =
      ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U)
  population : (coupled a P).fst = Action.population P first last
  conditional : ∀ᵐ p ∂Action.population P first last, kernel a p univ = 1
  drift : ∀ᵐ p ∂Action.population P first last,
    (∫ m, transportVelocity m ∂kernel a p) = pathSpeed trace p
  measured : (coupled a P).map phasePoint = phaseLaw D (cloud y i h)
  left : (comparison a P).fst = velocities P first last trace
  right : (comparison a P).snd = phaseLaw D (cloud y i h)
  localized : ∀ᵐ z ∂comparison a P, z.1.1 = z.2.1 ∧ error z ≤ 2*δ
  squared : (∫ z, error z^2 ∂comparison a P) = Windows.microscopic D y i h - pathAction P

theorem Assembled.pairing (q : Assembled h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Paired h a P :=
  ⟨q,fun _ ht _ m => q.fixed ht m,q.living,q.probability,q.mean,q.phase,q.left_marginal,
    q.right_marginal,q.support,q.comparison_cost l b n⟩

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



theorem Record.paired_limit (rec : d.Record p o draw E₀ B₀ Z F r)
    {δ : ℕ → ℝ} (k : ∀ j, 0 < δ j) (b : Tendsto δ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset Space, (∀ j, Cover (S j) (δ j)) ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ (a : ∀ j, ∀ v : S j, Segments p.E r.system i
            (Gross.Windows.weight (k j) i (S j) h v) v (δ j)) (P : ∀ j, Measure (Route (S j))),
          (∀ j, Paired h (a j) (P j)) ∧
          Tendsto (fun j => pathAction (P j)) atTop (𝓝 (Gross.Windows.microscopic p.E r.system i h)) ∧
          Tendsto (fun j => ∫ z, Gross.Splice.error z^2 ∂comparison (a j) (P j)) atTop (𝓝 0) := by
  obtain ⟨S,w,c⟩ := rec.joined_limit k b
  refine ⟨S,w,?_⟩
  intro i h m n
  obtain ⟨a,P,q,z⟩ := c i h m n
  have u (j : ℕ) := (q j).pairing (rec.enclosed i) m n
  refine ⟨a,P,u,z,?_⟩
  have e := (tendsto_const_nhds (x:=Gross.Windows.microscopic p.E r.system i h)).sub z
  simp only [sub_self] at e
  exact e.congr' (Eventually.of_forall fun j => (u j).squared.symm)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
