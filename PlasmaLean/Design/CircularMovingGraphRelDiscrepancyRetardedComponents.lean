/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedVertex
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedSky
public import PlasmaLean.Design.CircularMovingGraphRelRetardedGronwallBase

/-! # All six field components at a fixed vertex time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet
variable {m q α : Fin 6 → ℝ} {b : Symbol} {c : Retarded.Profile}
    {L t R : ℝ} {D : Set Space} {a : Space} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ}

/-- A single component supplied by the Maxwell response and the signed kinetic law. -/
structure Entry (t L : ℝ) (a : Space) (R : ℝ) (D : Set Space) (m : Fin 6 → ℝ)
    (rate : Fin 6 → ℝ → ℝ) (F Q : Slots ℝ) (G : Slots Space)
    (c : Retarded.Profile) (b : Symbol) (u : Space → ℝ) : Prop where
  finite : IntegrableOn u (ball a R)
  probe : Probe t L a R D F c b u
  balance : ∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
    tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) → Balance t L D m rate F Q G b K

def scalar (u : Space → Space) (i : Fin 3) (x : Space) := ⟪u x,EuclideanSpace.single i 1⟫

theorem vector_estimate (pm : ∀ i, 0 < m i) (sg : Sample.Singular L rate)
    (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0)
    {B : Fin 3 → Symbol} {J : Fin 3 → Retarded.Profile}
    (e : ∀ i, Smooth (B i)) (cc : ∀ i j, Continuous (J i j)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t : ℝ} {D : Set Space} {a : Space} {R : ℝ}
      {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ} {u : Space → Space},
      IsCompact D → closedBall a (R+t) ⊆ D → Envelope Y → (∀ y, 0 ≤ Y y) →
      Budget t L D α F Q G Y →
      (∀ i, Entry t L a R D m rate F Q G (J i) (B i) (scalar u i)) →
      ∀ᵐ x ∂volume.restrict (ball a R), ‖u x‖ ≤ A * wave t Y x := by
  choose C pc h using fun i => vertex pm (e i) (cc i) sg off
  let W := ∑ i, C i
  have p : 0 ≤ W := Finset.sum_nonneg fun i _ => pc i
  refine ⟨3*W,by positivity,?_⟩
  intro t D a R F Q G Y u cp sub env pos bg test
  have d i := h i cp sub (test i).finite env bg (test i).probe (test i).balance
  filter_upwards [ae_all_iff.mpr d] with x hx
  have g : 0 ≤ wave t Y x := integral_nonneg fun _ => pos _
  rw [mul_assoc]
  exact summed_components (mul_nonneg p g) fun i => (hx i).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=C) (fun i _ => pc i)
      (Finset.mem_univ i)) g)

/-- Each field entry has a separate signed scalar probe. -/
structure Both (t L : ℝ) (a : Space) (R : ℝ) (D : Set Space) (m q : Fin 6 → ℝ)
    (rate : Fin 6 → ℝ → ℝ) (F Q : Slots ℝ) (G : Slots Space)
    (E B : Space → Space) : Prop where
  electric : ∀ i, Entry t L a R D m rate F Q G
    (Retarded.charge m q (EuclideanSpace.single i 1))
    (Retarded.electric m q (EuclideanSpace.single i 1)) (scalar E i)
  magnetic : ∀ i, Entry t L a R D m rate F Q G 0
    (Retarded.magnetic m q (EuclideanSpace.single i 1)) (scalar B i)

theorem both_estimate (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (sg : Sample.Singular L rate)
    (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t : ℝ} {D : Set Space} {a : Space} {R : ℝ}
      {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ} {E B : Space → Space},
      IsCompact D → closedBall a (R+t) ⊆ D → Envelope Y → (∀ y, 0 ≤ Y y) →
      Budget t L D α F Q G Y → Both t L a R D m q rate F Q G E B →
      ∀ᵐ x ∂volume.restrict (ball a R), ‖E x‖ + ‖B x‖ ≤ A * wave t Y x := by
  obtain ⟨X,p,h⟩ := vector_estimate pm sg off
    (fun i => electric_smooth pm q (EuclideanSpace.single i 1))
    (fun i => charge_cont pm q (EuclideanSpace.single i 1))
  obtain ⟨Y',l,g⟩ := vector_estimate pm sg off
    (fun i => magnetic_smooth pm q (EuclideanSpace.single i 1))
    (J:=fun _ => 0) (fun _ _ => continuous_const)
  refine ⟨X+Y',add_nonneg p l,?_⟩
  intro t D a R F Q G Y E B cp sub env pos bg eq
  filter_upwards [h cp sub env pos bg eq.electric,g cp sub env pos bg eq.magnetic] with x hx j
  rw [add_mul]
  exact add_le_add hx j

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
