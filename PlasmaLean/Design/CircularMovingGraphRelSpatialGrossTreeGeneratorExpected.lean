/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorLinear

/-! # Exact unconditioned kinetic balance for every smooth product test -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {φ ψ : Space → ℝ} {r s : ℝ}
variable {θ : Space → ℝ}

theorem CadlagHistories.sub_balance (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (a : ContDiff ℝ ∞ θ)
    (r₀ : r ∈ I) (s₀ : s ∈ I) (l : ExpectedBalance R y i φ ψ r s)
    (m : ExpectedBalance R y i φ θ r s) : ExpectedBalance R y i φ (ψ-θ) r s := by
  have e : EqOn (rate R y i φ (ψ-θ))
      (fun t => rate R y i φ ψ t - rate R y i φ θ t) [[r,s]] :=
    fun _ k => p.rate_sub d f g a (uIcc_subset_Icc r₀ s₀ k)
  refine ⟨IntervalIntegrable.congr (e.symm.mono uIoc_subset_uIcc) (l.1.sub m.1),?_⟩
  rw [p.reward_sub d f.continuous g a s₀,p.reward_sub d f.continuous g a r₀,
    intervalIntegral.integral_congr e,intervalIntegral.integral_sub l.1 m.1,← l.2,← m.2]
  ring

theorem CadlagHistories.balance (p : CadlagHistories D y i 1 R) (l : Enclosed D y i)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (r₀ : r ∈ I) (s₀ : s ∈ I) (o : r ≤ s) : ExpectedBalance R y i φ ψ r s := by
  obtain ⟨A,z⟩ := l.2 ψ
  let w : Space → ℝ := fun v => ψ v ^ 2 + 1
  have b : ContDiff ℝ ∞ w := (g.pow 2).add contDiff_const
  have e : ∀ v, 0 ≤ w v := fun v => add_nonneg (sq_nonneg _) zero_le_one
  have k : ∀ v, 0 ≤ (ψ+w) v := by
    intro v
    change 0 ≤ ψ v + (ψ v ^ 2 + 1)
    nlinarith [sq_nonneg (ψ v + 1/2)]
  have j := p.sub_balance z.reg f (g.add b) b r₀ s₀
    (p.positive_balance l f (g.add b) k r₀ s₀ o)
    (p.positive_balance l f b e r₀ s₀ o)
  change ExpectedBalance R y i φ (ψ+w-w) r s at j
  rwa [add_sub_cancel_right] at j

/-- A single càdlàg path law per species realizes every smooth product
test and the unconditioned generator equation on all pulse intervals.
The signed phase source is included separately. A conditional martingale
identity against observations of the past would be a stronger property. -/
structure KineticBalance (D : Set Space) (y : SI.System W) (i : Fin 4)
    (R : Measure (Tree.Path D)) : Prop extends CadlagHistories D y i 1 R where
  integrable : ∀ φ ψ, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → ∀ t ∈ I,
    IntegrableOn (fun u => generator y i φ ψ t (pointPair i t u)) (present birth death t) R ∧
    Integrable (reaction y i φ ψ t) (phaseBox D y i)
  expected : ∀ φ ψ, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
    ∀ r ∈ I, ∀ s ∈ I, r ≤ s → ExpectedBalance R y i φ ψ r s

theorem kinetic_balance (l : Enclosed D y i) : ∃ R, KineticBalance D y i R := by
  obtain ⟨_,z⟩ := l.2 1
  obtain ⟨R,p⟩ := cadlag_histories l (h:=1) contDiff_const (fun _ => zero_le_one)
  refine ⟨R,p,?_,fun _ _ f g _ b _ e => p.balance l f g b e⟩
  intro φ ψ f g t k
  exact ⟨(p.operator_eq z.reg f g k).1,reaction_integrable z.reg y i f.continuous g.continuous t⟩

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


theorem Record.kinetic_balance (rec : d.Record p o draw E₀ B₀ Z F r) (i : Fin 4) :
    ∃ R, Gross.Tree.KineticBalance p.E r.system i R :=
  Gross.Tree.kinetic_balance (rec.enclosed i)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
