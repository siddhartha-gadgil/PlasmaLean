/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarProbe

/-! # Particle flux and electric work from compact tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

/-- The vector current recovered from the six-species phase cell. -/
def flowAt (e : ℝ) (u : Cell) :=
  readE (∫ y, u y • Species.weight masses (charges e) y ∂Species.μ)

def current (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (z : ℝ × ℝ) :=
  readE (flow e L g z)

variable (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    {L R : ℝ} {u : Cell}

private theorem electric_weight (y : Species.Momentum) :
    readE (Species.weight masses (charges e) y) = charges e y.1 • velocity y := by
  have j (x : Space) : readE (electric x) = x := by
    ext i
    fin_cases i <;> simp [readE,electric]
  rw [Species.weight,map_smul,j]
  rfl

theorem current_coord (u : Cell) (i : Fin 3) :
    integralTest (fun y => velocity y i * chargeTest e y) u = flowAt e u i := by
  let P := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 => ℝ) i
  rw [flowAt,← readE.integral_comp_comm (momentum_weight u e),
    ← PiLp.proj_apply (𝕜:=ℝ),← P.integral_comp_comm (readE.integrable_comp (momentum_weight u e))]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul,electric_weight,map_smul,map_smul]
  simp only [smul_eq_mul,chargeTest,P,PiLp.proj_apply,mul_comm (velocity y i)]

theorem current_work (u : Cell) :
    integralTest (fun y => charges e y.1 * ⟪E,velocity y⟫) u = ⟪E,flowAt e u⟫ := by
  rw [flowAt,← readE.integral_comp_comm (momentum_weight u e),
    ← integral_inner (readE.integrable_comp (momentum_weight u e))]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul,electric_weight,real_inner_smul_right,real_inner_smul_right]

def Supported (L : ℝ) (u : Cell) : Prop :=
  ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u y = 0

theorem Supported.test {f h : Species.Momentum → ℝ} (s : Supported L u) (j : L ≤ R)
    (d : ∀ y : Species.Momentum, y.2 ∈ closedBall (0:Space) R → f y = h y) :
    integralTest f u = integralTest h u := by
  apply integral_congr_ae
  filter_upwards [s] with y a
  by_cases k : y.2 ∈ closedBall (0:Space) L
  · rw [d _ (closedBall_subset_closedBall j k)]
  simp [a k]

theorem Supported.truncate_eq (s : Supported L u) (j : L ≤ R) (f : Species.Momentum → ℝ) :
    integralTest (truncate R f) u = integralTest f u :=
  s.test j fun _ a => Kinetic.truncate_eq f a

/-- Pairing of the weak generator with a product of one scalar spacetime
test and a six-species momentum probe. -/
def transport (f : Species.Momentum → ℝ) (e : ℝ) (E B : Space) (ν : Fin 6 → Space → ℝ)
    (u : Cell) (φ a b : ℝ) :=
  integralTest f u * a + integralTest (fun y => velocity y 2 * f y) u * b +
    integralTest (action e E B ν f) u * φ

theorem charge_transport (s : Supported L u) (j : L ≤ R) (φ a b : ℝ) :
    transport (truncate R (chargeTest e)) e E B ν u φ a b =
      integralTest (chargeTest e) u * a + flowAt e u 2 * b := by
  rw [transport,s.truncate_eq j,s.test j (h:=fun y => velocity y 2 * chargeTest e y)
    (fun y d => congrArg (velocity y 2 * ·) (truncate_eq _ d)),current_coord,
    s.test j (h:=fun _ => 0) (fun _ d => charge_action e E B ν d)]
  simp [integralTest]

theorem weight_transport (s : Supported L u) (j : L ≤ R) (φ a b : ℝ) :
    transport (truncate R weight) e E B ν u φ a b =
      integralTest weight u * a + integralTest (fun y => velocity y 2 * weight y) u * b +
      ⟪E,flowAt e u⟫ * φ := by
  rw [transport,s.truncate_eq j,s.test j (h:=fun y => velocity y 2 * weight y)
    (fun y d => congrArg (velocity y 2 * ·) (truncate_eq _ d)),
    s.test j (h:=fun y => charges e y.1 * ⟪E,velocity y⟫)
      (fun _ d => weight_action e E B ν d),current_work]

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
