/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupResponse

/-! # Relative electric response on the interior cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


def Quiet (b : Space) (J A : ℝ) (k : MaxwellGroup.Kernel) (u₀ : MaxwellGroup.State) :=
  ∀ t ∈ Icc 0 A, ∀ x ∈ ball b (J-t), readE (k.observe (MaxwellGroup.free t u₀) x) = 0

def Gauss (u₀ : MaxwellGroup.State) :=
  ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0

/-- The optical response constant precedes the mesh, the launch, the exponential
rate and the cone. Only the self-consistent part of the time integral incurs
an inverse exponential rate. -/
def Responds (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (h : ∀ i, Measurable (rate i)) (L S X K W Z : ℝ) :=
  ∀ {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Mild.Source q T ρ M N P G}
    {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : MaxwellGroup.History T}
    {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {f : ℝ → Total}
    {b : Space} {J A l I E C ε : ℝ} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell},
    Sensitivity G ρ C L Y q K W → Benchmark G ρ A C L Y V₀ →
    Background a h m pm k p D δ R x₀ u₀ u f A C L S X →
    Gauss u₀ → 0 ≤ ε → k.UnitAt ε → Quiet b J A k u₀ →
    ZoneClose (ball b J) I (f 0) (V₀ 0) → FieldBound b J A l E (Species.E k p u) →
    0 ≤ I → 0 ≤ E → K+W < l →
    FieldBound b (J-2*ε) A l (Z*(I+(I+E)/l)) (Species.E k p u)

theorem electric_response (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) (S X K W : ℝ) :
    ∃ Z ≥ 0, Responds m q pm h L S X K W Z := by
  let e (i : Fin 3) : Space := EuclideanSpace.single i 1
  choose M _ hM using fun i => cone_bound pm q (electric_smooth pm q (e i))
    (charge_cont pm q (e i)) h sg S X (K+W)
  refine ⟨3*‖M‖,by positivity,?_⟩
  intro T ρ M₀ N P R δ G a k p u D x₀ u₀ f b J A l I E C ε Y V z d r g pε j q₀ i y pi pe pl t ht x hx
  obtain ⟨χ,v⟩ := d.window b J
  have rel := v.relative z d r i y pi pe pl
  have ht' := Icc_subset_Icc_right r.horizon ht
  have l₀ := rel.exponent
  let B := ‖M‖ * (I+(I+E)*Real.exp (l*t)/l)
  have pb : 0 ≤ B := by unfold B; positivity
  have h₀ : ‖readE (k.observe (MaxwellGroup.free t u₀) x)‖ ≤ 0 := by
    rw [q₀ t ht x (ball_subset_ball (by linarith) hx),norm_zero]
  change ‖readE (k.observe (u (projIcc 0 T p t)) x)‖ ≤ _
  rw [projIcc_of_mem p ht']
  refine (Retarded.read_bound k readE _ _ x pb h₀ ?_).trans ?_
  · intro n
    rw [v.driven d.radial r.pulse g j ht' hx (e n)]
    exact (hM n rel (Probe.doubled j hx) ht).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm M n)) (by positivity))
  unfold B
  rw [zero_add,mul_assoc (3:ℝ) ‖M‖]
  rw [mul_assoc (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [div_eq_mul_inv]
  linarith only [le_mul_of_one_le_right pi (Real.one_le_exp (mul_nonneg l₀.le ht.1))]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
