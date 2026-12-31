/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipFactors

/-! # All six charged and neutral profiles retain local momentum control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

open Rel.Kernel.Local Rel.Transfer Isotropic
open Rel.Kernel.Local.Reaction (Parameters species_ae)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Pulse.Exterior
variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : ι → Fin 6 → Space → ℝ} {V : ι → ℝ → Cell}
    (r : ∀ i, Track b s P Q (u i) (V i))
    (seed : ∀ j : Fin 6, FamilyBound (fun i (_ : ℝ) => u i j))

open Rel.Kernel.Local.Reaction

def Tracked (V : ι → ℝ → Cell) (j : Fin 6) :=
  ∃ Y : ι → ℝ → Space → ℝ, FamilyBound Y ∧ ∀ i, Packet (V i) j (Y i)

include r seed

theorem solve {j : Fin 6} {A L : ι → ℝ → Space → ℝ}
    (a : FamilyBound A) (l : FamilyBound L)
    (ca : ∀ i, Coeff (A i)) (cl : ∀ i, Coeff (L i))
    (e : ∀ i, ∀ t ∈ Ioo (0:ℝ) 10,
      ∀ᵐ x, Isotropic.flow b s P (V i) t (j,x) =
        A i t x - L i t x * V i t (j,x)) :
    Tracked V j :=
  ⟨_,a.linear_law l (seed j) (fun i => (ca i).regular) (fun i => (cl i).regular),
    fun i => (r i).solve_slot (ca i).regular (cl i).regular (e i)⟩

theorem electrons (w : Windows s) : Tracked V 2 := by
  have n := amounts r s.v rfl 2
  have l := controlled (s.coldRate b P) V
  have h := controlled (s.hotRate b) V
  refine solve r seed ((l.mul (n.mul (fixed (Coeff.profile b.low)))).add
    (h.mul (n.mul (fixed (Coeff.profile b.high))))) ((l.add h).mul (fixed w.outer)) ?_ ?_ ?_
  · intro i
    have n := (r i).number s.v 2
    exact (((r i).rate (s.coldRate b P)).mul (n.mul (Coeff.profile b.low))).add
      (((r i).rate (s.hotRate b)).mul (n.mul (Coeff.profile b.high)))
  · exact fun i => (((r i).rate (s.coldRate b P)).add ((r i).rate (s.hotRate b))).mul w.outer
  intro i t ht
  filter_upwards [species_ae ((r i).law t (Ioo_subset_Icc_self ht)) 2] with x j
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place]
  ring

theorem ash : Tracked V 3 := by
  refine solve r seed ((controlled (s.alphaRate b) V).mul
    ((amounts r s.w s.shared 4).mul (fixed (Coeff.profile b.ash)))) (fixed Coeff.zero)
    (fun i => ((r i).rate (s.alphaRate b)).mul
      (((r i).number s.w 4).mul (Coeff.profile b.ash))) (fun _ => Coeff.zero) ?_
  intro i t ht
  filter_upwards [species_ae ((r i).law t (Ioo_subset_Icc_self ht)) 3] with x j
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place]

theorem fast (w : Windows s) : Tracked V 4 := by
  refine solve r seed ((gated s b V).mul (daughters r seed heliumChart))
    ((controlled (s.alphaRate b) V).mul (fixed w.fast))
    (fun i => (r i).gate.mul ((r i).product heliumChart channels.1 alpha_covariant))
    (fun i => ((r i).rate (s.alphaRate b)).mul w.fast) ?_
  intro i t ht
  filter_upwards [species_ae ((r i).law t (Ioo_subset_Icc_self ht)) 4,
    (r i).birth_eq heliumChart channels.1 (Ioo_subset_Icc_self ht)] with x j h
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place,h]
  ring

theorem neutral : Tracked V 5 := by
  refine solve r seed ((gated s b V).mul (daughters r seed neutronChart))
    (fixed Coeff.zero)
    (fun i => (r i).gate.mul ((r i).product neutronChart channels.2 neutron_covariant))
    (fun _ => Coeff.zero) ?_
  intro i t ht
  filter_upwards [species_ae ((r i).law t (Ioo_subset_Icc_self ht)) 5,
    (r i).birth_eq neutronChart channels.2 (Ioo_subset_Icc_self ht)] with x j h
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place,h]

theorem six (w : Windows s) (j : Fin 6) : Tracked V j := by
  fin_cases j
  · exact ⟨_,deuterium r seed,fun i => (r i).d_packet⟩
  · exact ⟨_,tritium r seed,fun i => (r i).t_packet⟩
  · exact electrons r seed w
  · exact ash r seed
  · exact fast r seed w
  · exact neutral r seed

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
