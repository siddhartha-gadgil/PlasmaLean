/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesHistory
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSpatial

/-! # Field observations from smooth Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {S : ℝ} (p : 0 ≤ S) (F : Field) (r : ℝ≥0∞) [Fact (1 ≤ r)]

abbrev propagate (u : History S) (s t : Window S) :=
  transport m q pm (E k p u) (B k p F u) r s.val t.val

theorem propagate_continuous (hr : r ≠ ⊤) :
    Continuous (fun z : History S × Window S × Window S × Lp ℝ r ν =>
      propagate m q pm k p F r z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let X := History S × Window S × Window S × Lp ℝ r ν
  have d : Tendsto (fun y : X => modulus k * dist y.1 z.1) (𝓝 z) (𝓝 0) := by
    simpa using ((continuous_fst : Continuous (Prod.fst : X → History S)).dist
      (continuous_const (y:=z.1)) |>.const_mul (modulus k)).tendsto z
  exact joint_limit m q pm (E k p z.1) (B k p F z.1) r hr
    (D := fun y : X => E k p y.1) (H := fun y : X => B k p F y.1)
    (S := fun y => y.2.1.val) (T := fun y => y.2.2.1.val)
    (s := z.2.1.val) (t := z.2.2.1.val)
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).tendsto z)
    ((continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto z)
    d (Eventually.of_forall fun y t _ x => compare k p F y.1 z.1 t x)
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto z)

def pathMap (hr : r ≠ ⊤) :
    C(History S × Window S × Window S × Lp ℝ r ν, Lp ℝ r ν) :=
  ⟨_,propagate_continuous m q pm k p F r hr⟩

theorem propagate_causal {u v : History S} {s t T : Window S}
    (h : ∀ j : Window S, j.val ≤ T.val → u j = v j)
    (hs : s.val ≤ T.val) (ht : t.val ≤ T.val) :
    propagate m q pm k p F r u s t = propagate m q pm k p F r v s t := by
  have e (a : ℝ) (ha : a ∈ uIcc s.val t.val) :
      u (projIcc 0 S p a) = v (projIcc 0 S p a) := by
    apply h
    exact (max_le T.property.1 ((min_le_right S a).trans
      (ha.2.trans (max_le hs ht))))
  apply transport_causal
  · intro a ha
    funext x
    change readE (k.observe (u _) x) = readE (k.observe (v _) x)
    rw [e a ha]
  · intro a ha
    funext x
    change readB (k.observe (u _) x) + F.val a x = readB (k.observe (v _) x) + F.val a x
    rw [e a ha]
