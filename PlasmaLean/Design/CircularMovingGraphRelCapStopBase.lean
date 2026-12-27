/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {q m : Fin 6 → ℝ} {S T ρ M N P R δ : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

def Source.prefix (a : Source q T ρ M N P G) (le : S ≤ T) :
    Source q S ρ M N P G where
  K := a.K
  joint := a.joint
  lip := a.lip
  zero := a.zero
  safe :=
    { start := a.safe.start
      growth := a.safe.growth
      loss := a.safe.loss
      joint := a.safe.joint.mono fun _ e => ⟨Icc_subset_Icc_right le e.1,e.2⟩
      lip := fun t ht => a.safe.lip t (Icc_subset_Icc_right le ht)
      gain := fun t ht => a.safe.gain t (Icc_subset_Icc_right le ht) }
  consumes := fun t ht => a.consumes t (Icc_subset_Icc_right le ht)
  charged := fun t ht => a.charged t (Icc_subset_Icc_right le ht)
  reach := fun t ht => a.reach t (Icc_subset_Icc_right le ht)

def prefixHistory (le : S ≤ T) (u : History T) : History S :=
  ⟨fun t => u ⟨t.val,Icc_subset_Icc_right le t.property⟩,
    u.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

theorem prefix_observed (le : S ≤ T) (u : History T) {ps : 0 ≤ S}
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    observedE k ps (prefixHistory le u) t = observedE k p u t := by
  ext1 x
  change readE (k.observe (prefixHistory le u (projIcc 0 S ps t)) x) =
    readE (k.observe (u (projIcc 0 T p t)) x)
  rw [projIcc_of_mem ps ht,projIcc_of_mem p (Icc_subset_Icc_right le ht)]
  rfl

theorem prefix_E (le : S ≤ T) (u : History T) {ps : 0 ≤ S} :
    EqOn (E k ps (prefixHistory le u)).val (E k p u).val (Icc 0 S) :=
  fun _ ht => congrArg (fun g : BoundedContinuousFunction Space Space => (g : Space → Space))
    (prefix_observed le u ht)

theorem prefix_B (le : S ≤ T) (u : History T) {ps : 0 ≤ S} :
    EqOn (B k ps D (prefixHistory le u)).val (B k p D u).val (Icc 0 S) := by
  intro t ht
  funext x
  change readB (k.observe (prefixHistory le u (projIcc 0 S ps t)) x) + D.val t x =
    readB (k.observe (u (projIcc 0 T p t)) x) + D.val t x
  rw [projIcc_of_mem ps ht,projIcc_of_mem p (Icc_subset_Icc_right le ht)]
  rfl

theorem prefix_flights (le : S ≤ T) (u : History T) {ps : 0 ≤ S}
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    flights m q pm k ps D 1 (prefixHistory le u) s t = flights m q pm k p D 1 u s t := by
  have sub : uIcc s t ⊆ Icc 0 S := uIcc_subset_Icc hs ht
  exact transport_causal _ _ _ _ _ _ ((prefix_E le u).mono sub) ((prefix_B le u).mono sub)

theorem Solves.prefix {F : ℝ → Total → Total}
    (e : Solves (flights m q pm k p D 1 u) ρ F x₀ T f) (ps : 0 ≤ S) (le : S ≤ T) :
    Solves (flights m q pm k ps D 1 (prefixHistory le u)) ρ F x₀ S f := by
  refine ⟨e.cont,fun t ht => ?_⟩
  apply (e.equation t (Icc_subset_Icc_right le ht)).trans
  have same (s) (hs : s ∈ Icc 0 S) :
      carry (flights m q pm k p D 1 u) ρ s t =
        carry (flights m q pm k ps D 1 (prefixHistory le u)) ρ s t := by
    unfold carry
    rw [prefix_flights (p:=p) le u hs ht]
  rw [same 0 ⟨le_rfl,ps⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [same s (uIcc_subset_Icc ⟨le_rfl,ps⟩ ht hs)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
