/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphGasLaunchPressure
public import PlasmaLean.Design.CircularMovingGraphGasPitch

/-! # Neutral thermal data and angular flights on the pressure-bearing domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set MeasureTheory Fields Bath
open Vacuum Axis Fields.QSRank CoilControl SmoothBoundary PhaseData Forms Stress CurvedFace
open scoped Classical ENNReal RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ψ : Space → V} {T : ℝ}
  {U : Set Space}
  {ι : Type} [Fintype ι] {M b₀ r : ι → ℝ}

/-- Exact prefix budgets for a common electric field obtained from the surviving gas. -/
def PitchHistory (B : Space → Space) (ψ : Space → V) (K : ℝ × ℝ → Space)
    (Q : ι → ℝ) (h : ℝ) (ν : ι → ℝ → ℝ) (f : GasState U T b₀ M) : Prop :=
    let θ := fun i r => angularStep (ν i r) h
    ∃ (w : ExitChart U K wallCell) (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ),
      w.Outward N J ∧ ∃ (x : ℕ → GasState U T b₀ M)
        (u : ∀ n, GasFlight B ψ U K wallCell N J h T b₀ M Q (x n)),
        x 0 = f ∧
        (∀ n i, (x (n+1)).val i = angularGas (θ i) ((u n).gas.val i)) ∧
        (∀ n i, 0 ≤ (u n).loss i) ∧
        (∀ n i, 0 ≤ angularLoss (θ i) U T ((u n).gas.val i)) ∧
        (∀ n i, gasMass U ((x n).val i) + ∑ j ∈ Finset.range n, (u j).loss i =
          gasMass U (f.val i)) ∧
        ∀ n, totalFree ψ U T b₀ M Q (x n).val +
          (∑ j ∈ Finset.range n, ((∑ i, angularLoss (θ i) U T ((u j).gas.val i)) +
            (u j).output)) = totalFree ψ U T b₀ M Q f.val

namespace TraceVacuum

variable {C : Set Space} {n : ℕ} {l : ℝ} {j : Jet C n} {a b d e : AnglePoint → Space}
  (v : TraceVacuum l j a b d e) {p q : ℝ}

theorem gas_pressure (pq : q < p) (zq : 0 < q) :
    Measurable (v.pressure p q) ∧ ∀ y, v.pressure p q y ∈ Icc 0 p := by
  refine ⟨measurable_const.piecewise v.dom.oi.measurableSet
    (measurable_const.piecewise v.dom.oo.measurableSet measurable_const),?_⟩
  intro y
  have zp := (zq.trans pq).le
  unfold pressure
  by_cases c : y ∈ core v.R v.z
  · rw [piecewise_eq_of_mem _ _ _ c]
    exact ⟨zp,le_rfl⟩
  rw [piecewise_eq_of_notMem _ _ _ c]
  by_cases o : y ∈ core v.S v.w
  · rw [piecewise_eq_of_mem _ _ _ o]
    exact ⟨zq.le,pq.le⟩
  rw [piecewise_eq_of_notMem _ _ _ o]
  exact ⟨le_rfl,zp⟩

/-- One initial gas with the stress of the two pressure cells, for all
available magnetic approximants and every admissible pitch law and time step. -/
theorem pressure_mesh (pq : q < p) (zq : 0 < q)
    (pt : 0 < T) (pm : ∀ i, 0 < M i) (pb : ∀ i, 0 < b₀ i)
    (Q : ι → ℝ) (pr : ∀ i, 0 ≤ r i) (total : ∑ i, r i = 1) (neutral : ∑ i, Q i * r i = 0)
    (s : ContDiff ℝ 2 ψ) (cp : HasCompactSupport ψ)
    (van : ∀ y ∈ frontier (core v.S v.w), ψ y = 0) :
    ∃ f : GasState (core v.S v.w) T b₀ M,
      (∀ i, f.val i = cellGas T (M i)
        (partialNumber T (core v.S v.w) (v.pressure p q) r i)) ∧
      totalMoment ψ (core v.S v.w) Q f.val = 0 ∧
      (∀ x ∈ core v.S v.w, ∀ a d : Space,
        (∑ i, ∫ v', M i * ⟪a,v'⟫ * ⟪d,v'⟫ * f.val i (x,v')) =
          v.pressure p q x * ⟪a,d⟫) ∧
      ∀ (B : Space → Space), MeshDomain B (core v.S v.w) (torusMap v.S v.w) →
        ∀ h : ℝ, 0 ≤ h → ∀ ν : ι → ℝ → ℝ, (∀ i, Measurable (ν i)) →
          PitchHistory B ψ (torusMap v.S v.w) Q h ν f := by
  obtain ⟨R,bd⟩ := cp.exists_bound_of_continuous s.continuous
  have fin : volume (core v.S v.w) ≠ ∞ :=
    (measure_mono subset_closure |>.trans_lt v.dom.co.measure_lt_top).ne
  obtain ⟨m,b⟩ := v.gas_pressure pq zq
  obtain ⟨f,fm,ch,te⟩ := pressure_launch pt pm pb v.dom.oo fin m.aestronglyMeasurable
    (fun x _ => (b x).1) (fun x _ => (b x).2) pr total neutral s.continuous (fun x _ => bd x)
  exact ⟨f,fm,ch,te,fun _ md _ ph ν c => md.pitch v.dom.oo s cp van ph pt pm Q ν c f⟩

end TraceVacuum

end PlasmaLean.Circular.Construction.Flow.Persist
