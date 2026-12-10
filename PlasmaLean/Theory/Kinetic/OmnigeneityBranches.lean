/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.AvailableEnergy
public import PlasmaLean.Theory.Kinetic.MirrorActionEnvelope
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Partial and piecewise omnigeneity for marked bounce actions

At fixed surface, energy and moment, a regular well has a pair of simple mirrors
continued across field-line labels. The application supplies the marked classes, their
regular labels, the associated actions and the physical merger incidence. A pitch band
restricts the fixed parameters. A compound well instead introduces matching between
different classes at the *same* parameters. The action on a regular class can be sampled
away from a singular mirror when checking its class value.

These predicates describe zero-orbit-width action geometry. The existing
`Boozer.OmnigenousOn` describes exact radial return for supplied guiding-centre orbits.
A kinetic joining law, a thermal transport bound, and a realization of the marks by a
magnetic field each require separate evidence.

Sources: Parra et al., Nuclear Fusion 55 (2015), Eqs. (3)–(8),
doi:10.1088/0029-5515/55/3/033005. Velasco et al., PRL 133 (2024), Eqs. (3)–(5)
and the sum rule following Eq. (5), doi:10.1103/PhysRevLett.133.185101. Research note N-221.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Kinetic.OmnigeneityBranches

open Set MeasureTheory

/-- Supplied well marks at fixed parameters. Several wells may occur on one line. Only
values at regular labels enter the predicates. The marks must come from continuation
of physical wells when using this interface for a field. -/
structure MarkedActions (Parameter Well Label : Type*) where
  /-- Field-line labels where the specified well has regular mirrors. -/
  regular : Parameter → Well → Set Label
  /-- Action of the specified well at the given field-line label. -/
  action : Parameter → Well → Label → ℝ

variable {P W L : Type*} (D : MarkedActions P W L) {band smaller : Set P}

/-- Construct action data from an arclength strength profile and marked intervals.
Parameters are (surface, positive pitch). The existing first-hit predicate checks the
interior and the endpoints. Opposite strict derivative signs require simple mirrors. -/
def ofMirrorIntervals (B : ℝ → ℝ → ℝ → ℝ)
    (left center right : ℝ × ℝ → W → ℝ → ℝ) : MarkedActions (ℝ × ℝ) W ℝ where
  regular p w := {a | 0 < p.2 ∧ ContinuousOn (B p.1 a) (Icc (left p w a) (right p w a)) ∧
    MirrorActionEnvelope.LaunchWell (B p.1 a) (center p w a) p.2⁻¹ (left p w a) (right p w a) ∧
    deriv (B p.1 a) (left p w a) < 0 ∧ 0 < deriv (B p.1 a) (right p w a)}
  action p w a := AvailableEnergy.NormalizedBounceAction B (left p w a) (right p w a) p.1 a p.2

/-- Every regular marked interval in this construction has strictly positive action. -/
theorem ofMirrorIntervals_action_pos (B : ℝ → ℝ → ℝ → ℝ)
    (left center right : ℝ × ℝ → W → ℝ → ℝ) {p : ℝ × ℝ} {w : W} {a : ℝ}
    (ha : a ∈ (ofMirrorIntervals B left center right).regular p w) :
    0 < (ofMirrorIntervals B left center right).action p w a := by
  obtain ⟨hp, hc, well, _, _⟩ := ha
  have hlr := well.left_lt.trans well.lt_right
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hlr
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr.le]
    fun_prop
  · intro x hx
    have hmul := mul_lt_mul_of_pos_left (well.accessible x hx) hp
    rw [mul_inv_cancel₀ hp.ne'] at hmul
    exact Real.sqrt_pos.mpr (lt_max_of_lt_right (sub_pos.mpr hmul))

/-- Action independence on each regular class, for a predeclared parameter band. -/
def PartialActionInvariantOn (band : Set P) : Prop :=
  ∀ p ∈ band, ∀ w, ∀ a ∈ D.regular p w, ∀ b ∈ D.regular p w, D.action p w a = D.action p w b

/-- Restricting the chosen pitch or energy band preserves action invariance. -/
theorem PartialActionInvariantOn.mono (h : PartialActionInvariantOn D band)
    (incl : smaller ⊆ band) : PartialActionInvariantOn D smaller :=
  fun p hp => h p (incl hp)

/-- At fixed parameters a partially invariant action factors through the well mark on
regular labels. The assigned value for an empty class has no significance. -/
theorem PartialActionInvariantOn.exists_classValues (h : PartialActionInvariantOn D band)
    {p : P} (hp : p ∈ band) :
    ∃ v : W → ℝ, ∀ w, ∀ a ∈ D.regular p w, D.action p w a = v w := by
  classical
  refine ⟨fun w => if e : (D.regular p w).Nonempty then D.action p w e.choose else 0, ?_⟩
  intro w a ha
  have e : (D.regular p w).Nonempty := ⟨a, ha⟩
  simpa only [dite_eq_left e] using h p hp w a ha e.choose e.choose_spec

/-- A compound well joins at least two distinct child wells. Multiplicities from
different physical intervals require distinct marks. -/
structure CompoundWell (Well : Type*) where
  /-- Mark for the compound interval. -/
  whole : Well
  /-- Distinct marks for the component intervals. -/
  parts : Finset Well
  /-- A juncture has more than one component. -/
  two_le : 2 ≤ parts.card
  /-- The compound interval is distinct from its components. -/
  whole_not_mem : whole ∉ parts

/-- The active classes carry well-defined regular values and the compound value is
the sum of the component values. Nonemptiness prevents a missing branch from
supplying an arbitrary value to make the sum agree. -/
def MatchesCompound (p : P) (m : CompoundWell W) : Prop :=
  (D.regular p m.whole).Nonempty ∧ (∀ w ∈ m.parts, (D.regular p w).Nonempty) ∧
    ∀ a ∈ D.regular p m.whole, ∀ b : W → L, (∀ w ∈ m.parts, b w ∈ D.regular p w) →
      D.action p m.whole a = ∑ w ∈ m.parts, D.action p w (b w)

/-- A merger with strictly positive component actions has a genuine finite jump
between its compound value and each of its component values. -/
theorem MatchesCompound.component_lt {p : P} {m : CompoundWell W}
    (h : MatchesCompound D p m) {a : L} (ha : a ∈ D.regular p m.whole) (b : W → L)
    (hb : ∀ w ∈ m.parts, b w ∈ D.regular p w) (pos : ∀ w ∈ m.parts, 0 < D.action p w (b w))
    {w : W} (hw : w ∈ m.parts) : D.action p w (b w) < D.action p m.whole a := by
  classical
  have hn : (m.parts.erase w).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hw]
    have := m.two_le
    omega
  have hpos := Finset.sum_pos (fun i hi => pos i (Finset.mem_of_mem_erase hi)) hn
  rw [h.2.2 a ha b hb, ← Finset.sum_erase_add _ _ hw]
  exact lt_add_of_pos_left _ hpos

/-- On the declared parameter band, regular actions are constant in each of finitely
many active classes. Every supplied physical juncture satisfies additive matching.
The application supplies a complete marking of the domain and its junctures. -/
structure PiecewiseActionInvariantOn (band : Set P) (junctures : P → Set (CompoundWell W)) :
    Prop where
  /-- No action variation within one continued regular class. -/
  regular_invariant : PartialActionInvariantOn D band
  /-- There are finitely many occupied classes at each fixed parameter. -/
  finite_classes : ∀ p ∈ band, {w | (D.regular p w).Nonempty}.Finite
  /-- All incident actions at each compound well obey the finite sum rule. -/
  junction_balance : ∀ p ∈ band, ∀ m ∈ junctures p, MatchesCompound D p m

variable {junctures : P → Set (CompoundWell W)}

/-- Restricting the band preserves all merger obligations on the retained parameters. -/
theorem PiecewiseActionInvariantOn.mono (h : PiecewiseActionInvariantOn D band junctures)
    (incl : smaller ⊆ band) : PiecewiseActionInvariantOn D smaller junctures where
  regular_invariant := h.regular_invariant.mono D incl
  finite_classes p hp := h.finite_classes p (incl hp)
  junction_balance p hp := h.junction_balance p (incl hp)

/-- Two unequal actions on the same regular class disprove the partial criterion. -/
theorem not_partial_of_sameBranch {p : P} {w : W} {a b : L} (hp : p ∈ band)
    (ha : a ∈ D.regular p w) (hb : b ∈ D.regular p w) (hne : D.action p w a ≠ D.action p w b) :
    ¬ PartialActionInvariantOn D band :=
  fun h => hne (h p hp w a ha b hb)

/-- Relabelling into finitely many classes cannot account for a continuously varying
action on a connected family of regular marked samples. The mark itself may jump. -/
theorem PiecewiseActionInvariantOn.eq_on_preconnected {X : Type*} [TopologicalSpace X]
    (h : PiecewiseActionInvariantOn D band junctures) {p : P} (hp : p ∈ band)
    {s : Set X} (hs : IsPreconnected s) (mark : X → W) (label : X → L)
    (regular : ∀ x ∈ s, label x ∈ D.regular p (mark x))
    (cont : ContinuousOn (fun x => D.action p (mark x) (label x)) s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    D.action p (mark x) (label x) = D.action p (mark y) (label y) := by
  obtain ⟨v, hv⟩ := h.regular_invariant.exists_classValues D hp
  apply hs.constant_of_mapsTo ((h.finite_classes p hp).image v).isDiscrete cont _ hx hy
  intro z hz
  exact ⟨mark z, ⟨label z, regular z hz⟩, (hv _ _ (regular z hz)).symm⟩

/-- On one arclength trace, the existing normalized action on a compound interval equals
the sum on adjacent pieces. To use this at a merger, identify the limiting intervals
and actions with this trace. Integrability suffices even at a degenerate mirror. -/
theorem normalizedBounceAction_compound (B : ℝ → ℝ → ℝ → ℝ) (ψ α lam : ℝ)
    (cut : ℕ → ℝ) (n : ℕ)
    (integrable : ∀ k < n, IntervalIntegrable
      (fun l => Real.sqrt (max 0 (1 - lam * B ψ α l))) volume (cut k) (cut (k + 1))) :
    AvailableEnergy.NormalizedBounceAction B (cut 0) (cut n) ψ α lam =
      ∑ k ∈ Finset.range n, AvailableEnergy.NormalizedBounceAction B (cut k) (cut (k + 1))
        ψ α lam :=
  (intervalIntegral.sum_integral_adjacent_intervals integrable).symm

/-! ## Finite action tables -/

/-- The two component marks 0 and 1 join into mark 2. -/
def binaryMerger : CompoundWell (Fin 3) where
  whole := 2
  parts := {0, 1}
  two_le := by norm_num
  whole_not_mem := by norm_num

/-- Algebraic witness. At parameter `false` the regular class values are 1, 2 and
`3 + error`. At `true` the action also varies with the positive line label. -/
def splitExample (error : ℝ) : MarkedActions Bool (Fin 3) ℝ where
  regular _ _ := Ioi 0
  action p w a := (w.val : ℝ) + 1 + (if w = 2 then error else 0) + (if p then a else 0)

/-- On the selected band all regular classes are invariant even for a bad merger sum. -/
theorem splitExample_partial (error : ℝ) :
    PartialActionInvariantOn (splitExample error) {false} := by
  intro p hp w a _ b _
  obtain rfl : p = false := hp
  rfl

/-- The positive-pitch-label fixture passes the piecewise test precisely when the
compound action is 3. Its two component actions differ by one. -/
theorem splitExample_piecewise_iff (error : ℝ) :
    PiecewiseActionInvariantOn (splitExample error) {false} (fun _ => {binaryMerger}) ↔
      error = 0 := by
  constructor
  · intro h
    obtain ⟨_, _, balance⟩ := h.junction_balance false rfl binaryMerger rfl
    have eqn := balance 1 zero_lt_one (fun _ => 1) (fun _ _ => zero_lt_one)
    norm_num [splitExample, binaryMerger] at eqn
    linarith
  · rintro rfl
    refine ⟨splitExample_partial 0, fun _ _ => Set.toFinite _, ?_⟩
    intro p hp m hm
    obtain rfl : p = false := hp
    obtain rfl : m = binaryMerger := hm
    refine ⟨⟨1, zero_lt_one⟩, fun _ _ => ⟨1, zero_lt_one⟩, ?_⟩
    intro a _ b _
    norm_num [splitExample, binaryMerger]

/-- Enlarging the selected band encounters two different positive actions in the same well. -/
theorem splitExample_not_partial_univ (error : ℝ) :
    ¬ PartialActionInvariantOn (splitExample error) Set.univ := by
  apply not_partial_of_sameBranch (splitExample error) (p := true) (w := 0) (a := 1) (b := 2)
    (Set.mem_univ _) zero_lt_one zero_lt_two
  norm_num [splitExample]

end PlasmaLean.Kinetic.OmnigeneityBranches
