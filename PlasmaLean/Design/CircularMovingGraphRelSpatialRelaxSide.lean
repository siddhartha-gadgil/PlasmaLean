/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSigned
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLinkedSI

/-! # Isolating the positive half of the meridional detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction
open Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)

/-- The cutoff is chosen at unit scale before the kinetic parameters. -/
theorem positive_side :
    ∃ h : ℝ, 0 < h ∧ ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
    ∀ᶠ Λ : ℝ in atTop, ∀ z ∈ collar d.v Λ 13,
      let y := Dilation.back Λ z
      |y 1| < h → g y = if 0 < y 0 then 1 else 0 := by
  let rho (z : Space) := z 0 ^ 2 + z 1 ^ 2
  have cr : Continuous rho := by unfold rho; fun_prop
  obtain ⟨y,hy,min⟩ := d.v.dom.co.exists_isMinOn
    ⟨_,subset_closure (d.v.dom.nested d.wall.pressure.2.1)⟩ cr.continuousOn
  have py : 0 < rho y := body_axial d.v hy
  let h := Real.sqrt (rho y)/2
  have p : 0 < h := half_pos (Real.sqrt_pos.mpr py)
  have b : 2*h^2 < rho y := by
    unfold h
    rw [div_pow,Real.sq_sqrt py.le]
    linarith
  have op : IsOpen {z | 2*h^2 < rho z} := isOpen_lt continuous_const cr
  have sub : closure (core d.v.S d.v.w) ⊆ {z | 2*h^2 < rho z} :=
    fun _ hz => b.trans_le (min hz)
  obtain ⟨δ,pδ,e⟩ := d.v.dom.co.exists_cthickening_subset_open op sub
  let K := cthickening δ (closure (core d.v.S d.v.w))
  have k : IsCompact K := d.v.dom.co.cthickening
  have o : IsOpen {x : Space | 0 < x 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have c : IsClosed {x : Space | h ≤ x 0} := isClosed_le continuous_const (by fun_prop)
  obtain ⟨D,l,u,r⟩ := exists_compact_between (k.inter_right c) o
    (fun x hx => p.trans_le hx.2)
  obtain ⟨g,sm,m,f,eq⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_interior (k.inter_right c).isClosed u
  have j : HasCompactSupport g := by
    apply l.of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport,f]
    exact closure_minimal interior_subset l.isClosed
  refine ⟨h,p,g,sm,j,fun z => m (mem_range_self z),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),carrier_eventually d.v pδ] with Λ pl hΛ z hz
  intro w hw
  have iy : w ∈ K := hΛ (carrier_contains d.v pl
    (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _ hz))
  split
  next t =>
    apply (eq _).mp
    refine ⟨iy,?_⟩
    change h ≤ w 0
    have l : 2*h^2 < w 0 ^ 2 + w 1 ^ 2 := e iy
    have a : w 1 ^ 2 < h^2 := sq_lt_sq.mpr (by rwa [abs_of_pos p])
    nlinarith
  next t =>
    by_contra n
    have a : w ∈ Function.support g := n
    rw [f] at a
    exact t (r (interior_subset a))

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
