/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonFace

/-! # Local physical Maxwell and launch hypotheses for the comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

open Rel.Transfer Column.Change
variable {V : ℕ → Spacetime → Values} {Q : LineSlots} {G : SpaceSlots}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {a : ℕ → Space} {s : Sensors}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {I : Species.Phase → ℝ} {K C₀ : ℝ}


def electricAt (U : Spacetime → Values) (s : ℝ) (x : Space) :=
  Transport.electric (U (WithLp.toLp 2 (s,x)))

def magneticAt (U : Spacetime → Values) (s : ℝ) (x : Space) :=
  Transport.magnetic (U (WithLp.toLp 2 (s,x)))

def Equations (T L e : ℝ) (g : SpaceSlots) (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space) :=
  ∀ {b : Space} {ρ : ℝ} {U : Spacetime → Values} {A : Set Space} {R : ℝ},
    IsCompact A → A ⊆ ball b ρ → L ≤ R →
    Measurable U → IntegrableOn U (window T b ρ) → Lab.FieldOn T L e g Y H₀ b ρ U →
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Maxwell.Solution t R A masses (charges e) (slots (cropped L g))
        (Transport.electric ∘ U) (Transport.magnetic ∘ U) 0
        (fun x => readB (Y x) + H₀ x) (electricAt U t) (magneticAt U t)

structure Initial (_r : Realization T e M P D Z L d par angle H l r₀)
    (I : Species.Phase → ℝ) (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space) : Prop where
  integrable : ∀ ρ, MemLp I 2 (Species.ν.restrict (ball 0 ρ ×ˢ univ))
  particles : ∀ A : Set Space, ∀ᵐ x, x ∈ A ∩ Function.support (shield c T) →
    ∀ᵐ p ∂Species.μ, I (x,p) = rotate c.O (lineLaunch l r₀ Z (c.axial x)) p
  magnetic : ∀ A : Set Space, ∀ᵐ x ∂volume.restrict A,
    |c.axial x| < T+2 → readB (Y x) + H₀ x = c.O.symm (H (c.axial x))

structure Input (S : ℝ) (s : Sensors) (g : SpaceSlots) (I : Species.Phase → ℝ)
    (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space) : Prop where
  time : T < S
  fast : s.w.χ = Rel.Transfer.Window.alphaGate
  plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1
  evolution : LocalDynamics s d par masses (charges e) angle S L g I Y H₀
  initial : Initial c r I Y H₀

theorem Observed.restrict (o : Observed c r g W Y H₀ B V b ρ U)
    (t₀ : t ≤ T) (sub : A ⊆ ball b ρ) :
    Integrable U (region t A) ∧ ∀ᵐ x ∂region t A, ‖U x‖ ≤ B := by
  have j : sectionSet t A ⊆ window T b ρ :=
    fun _ x => ⟨Ioo_subset_Ioo_right t₀ x.1,sub x.2⟩
  exact ⟨o.finite.mono_set j,ae_mono (Measure.restrict_mono j le_rfl) o.bd⟩

theorem Input.tensor {a₀ : ℕ → Space} (a : Input c r S s g I Y H₀) (w : Sample τ v S L C a₀ s par F z g)
    (src : Law S L s par d (cropped L g) G) (lr : L ≤ R)
    (off : ∀ i y p, p ∉ closedBall (0:Space) R → G i y p = 0)
    (q : Observed c r g W Y H₀ B V b ρ U) (k : IsCompact A) (sub : A ⊆ ball b ρ)
    (pt : t ∈ Ioo 0 T) :
    TensorLaw t R A masses angle (slots (cropped L g)) (slots G) (Lab.forcePart e L g U)
      (shield c T) (fun x => rotate c.O (lineLaunch l r₀ Z (c.axial x))) :=
  Lab.physical w k src lr r.sing (q.restrict c r pt.2.le sub).1
    ⟨pt.1,pt.2.trans a.time⟩ a.fast a.plateau off r.measurable a.evolution sub
    q.field pt.2.le a.initial.integrable (a.initial.particles A)

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
