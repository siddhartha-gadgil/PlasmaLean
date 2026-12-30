/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinSlice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinSide

/-! # Conditional charge applied to the active part of a bin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}
namespace Bin

def charge (a b : I) (y : SI.System W) (i : Fin 4) (χ h : Space → ℝ) (u : Jet Phase) (z : Book) :=
  delta a b (gate y i χ u) z - (side a h).indicator (delta a b u) z +
    along (flow i χ u) a b z

theorem charge_mean (d : Cuts.Regular D) (p : Process D y i P)
    (ab : a ≤ b) (e₀ : u ∈ tests y i) (l : Continuous h) (c : ContDiff ℝ ∞ χ)
    (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Integrable (charge a b y i χ h u) P ∧
    (∫ z, charge a b y i χ h u z ∂P) = ∫ s in slice a b, flow i χ u s ∂occupied D y i 0 10 := by
  have j := gate_mem e₀ c
  obtain ⟨f,g⟩ := flow_int d e₀ c q
  have o : MeasurableSet[available a] (side a h) :=
    measurableSet_lt measurable_const (l.measurable.comp (p.adapted a).measurable.snd.fst)
  have m : MeasurableSet (side a h) := available.le _ _ o
  have x := delta_int (a:=a) (b:=b) p j
  have e := (delta_int (a:=a) (b:=b) p e₀).indicator m
  obtain ⟨k,r⟩ := mean d p a b f g
  refine ⟨(x.sub e).add k,?_⟩
  have z := delta_mean p j ab (A:=univ) MeasurableSet.univ
  rw [setIntegral_univ] at z
  unfold charge
  rw [integral_add (x.sub' e) k,integral_sub x e,integral_indicator m,
    z,delta_mean p e₀ ab o,sub_zero,zero_add,r]

theorem charge_eq (d : Cuts.Regular D) (p : Process D y i P) (ab : a ≤ b) (e₀ : u ∈ tests y i)
    (h : Space → ℝ) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂P, charge a b y i χ h u z =
      gap a χ h z (travel z b) * u.1 (travel z b) - gap a χ h z (travel z a) * u.1 (travel z a) -
      along (fun s => gap a χ h z s * u.2.1 s) a b z := by
  obtain ⟨_,f,g⟩ := regularity d e₀
  obtain ⟨l,b₀⟩ := flow_int d e₀ c q
  obtain ⟨_,n,j⟩ := regularity d (gate_mem e₀ c)
  filter_upwards [delta_eq d p e₀ ab,delta_eq d p (gate_mem e₀ c) ab,(p.integrable _ f g).1,
    (p.integrable _ l b₀).1,(p.integrable _ n j).1] with z e w x r t
  have v : along (fun s => gap a χ h z s * u.2.1 s) a b z =
      along (gate y i χ u).2.1 a b z - along (flow i χ u) a b z -
        label a h z * along u.2.1 a b z := by
    unfold along
    rw [← integral_sub (t.mono_set inter_subset_right) (r.mono_set inter_subset_right),
      ← integral_const_mul,← integral_sub ((t.mono_set inter_subset_right).sub' (r.mono_set inter_subset_right))
        ((x.mono_set inter_subset_right).const_mul _)]
    apply integral_congr_ae
    filter_upwards with s
    simp only [gate_drift,gap]
    ring
  have t : (side a h).indicator (delta a b u) z = label a h z * delta a b u z := by
    by_cases k : z ∈ side a h <;> simp [label,k]
  rw [charge,t,e,w,v]
  simp only [gate,Jet.product,scalar,gap]
  ring

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
