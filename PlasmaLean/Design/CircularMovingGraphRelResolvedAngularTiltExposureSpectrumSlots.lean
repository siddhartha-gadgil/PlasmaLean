/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumData

/-! # Lifting the single-clock angular corrector to arbitrary exposures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

variable (a : Spectrum)
    {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}

/-- Realize an arbitrary finite or infinite input rate on slot 3 of
the previously solved system. Spatial transport and species charges
play no role in this angular auxiliary problem. -/
def anchor (i : Fin 6) : Rates where
  k j := if j = 1 then 1 else if j = 3 then a.k i else 0
  lost := {j | j = 3 ∧ i ∈ a.lost}
  pos j := by split_ifs <;> first | exact a.pos i | norm_num
  zero j h := by
    obtain ⟨rfl,l⟩ := h
    simp [a.zero _ l]
  keep j h k := by
    have : j = 3 := k.1
    omega
  d := by norm_num
  t := by norm_num
  e := by norm_num

def copySlot (i : Fin 6) (X : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  X s (z.1,i,z.2.2)

def collect (G : Fin 6 → ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  G z.2.1 s (z.1,3,z.2.2)

theorem copy_profile (i : Fin 6) (h : Profile X) : Profile (copySlot i X) := by
  obtain ⟨R,p,r,l,b⟩ := h.support
  exact ⟨fun _ => h.smooth i,R,p,r,l,fun t z => b t (z.1,i,z.2.2)⟩

theorem collect_profile {G : Fin 6 → ℝ → Species.Phase → ℝ}
    (h : ∀ i, Profile (G i)) : Profile (collect G) := by
  choose R p r l b using fun i => (h i).support
  obtain ⟨i,_,u⟩ := Finset.exists_max_image Finset.univ R Finset.univ_nonempty
  obtain ⟨j,_,v⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨fun i => (h i).smooth 3,R i,p i,r j,l j,?_⟩
  intro t z c
  obtain ⟨x,y,w⟩ := b z.2.1 t (z.1,3,z.2.2) c
  exact ⟨x.trans (u _ (Finset.mem_univ _)),(v _ (Finset.mem_univ _)).trans y,
    w.trans (u _ (Finset.mem_univ _))⟩

def Flexible (G : ℝ → Species.Phase → ℝ) : Prop :=
  ∀ i, (a.anchor i).Flexible (copySlot i G)

theorem flexible_zero : a.Flexible 0 := fun i => (a.anchor i).flexible_zero

theorem packet_flexible {G : Species.Phase → ℝ} (h : Packets G) :
    a.Flexible (fun _ => G) := by
  intro i
  apply (a.anchor i).packet_flexible (G := fun z => G (z.1,i,z.2.2))
  intro P k b u
  refine h (fun f => P (fun z => f (z.1,i,z.2.2))) k
    (fun _ _ x y => b _ _ x y) ?_
  intro A p v n
  exact u (fun z => A (z.1,i,z.2.2))
    ⟨copy_profile i p.toProfile,fun t x _ => p.constant t x i⟩ v n

variable {a}

theorem Flexible.blend (h : a.Flexible X) (k : a.Flexible Y)
    {g : ℝ → ℝ} (v : ContDiff ℝ ∞ g) : a.Flexible (Exposure.blend g X Y) :=
  fun i => (h i).blend (k i) v

theorem Flexible.attain (h : a.Flexible X) :
    Profile X ∧ ∃ Y Z, a.Pair Y Z ∧ a.rhs Y Z = X := by
  have f : ∀ i, (a.anchor i).Attain (copySlot i X) := fun i => (h i).attain
  choose G H p w using fun i => (f i).2
  have m := collect_profile (fun i => (f i).1)
  refine ⟨m,collect G,collect H,⟨⟨collect_profile (fun i => (p i).lead.toProfile),
    fun z => (p z.2.1).lead.init _⟩,collect_profile (fun i => (p i).aux),?_,?_⟩,?_⟩
  · exact fun i k => (p i).radial 3 ⟨rfl,k⟩
  · exact fun i k => (p i).off 3 (fun z => k z.2)
  funext s z
  have e := congrFun (congrFun (w z.2.1) s) (z.1,3,z.2.2)
  have l : (a.anchor z.2.1).k 3 = a.k z.2.1 := by simp [anchor]
  simp only [Rates.rhs,generator,l,copySlot] at e
  exact e

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
