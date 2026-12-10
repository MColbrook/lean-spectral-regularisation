module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem cacheMap_bounds : ∀ p ∈ cacheMap, Protected p.1 ∧
    (p.2 < 3200 ∨ 3204 ≤ p.2 ∧ p.2 < 125000) := by
  unfold Protected cacheMap
  decide

theorem inputs_transfer {r c src fac : ℕ} {s t : MachineState}
    (h : Inputs r c src fac s) (hf : ∀ i,Protected i → t.indices i=s.indices i) :
    Inputs r c src fac t := by
  constructor
  · exact (hf 125000 (by unfold Protected; decide)).trans h.rows_eq
  · exact (hf 125001 (by unfold Protected; decide)).trans h.cols_eq
  · exact (hf 125002 (by unfold Protected; decide)).trans h.source_eq
  · exact (hf 125003 (by unfold Protected; decide)).trans h.factors_eq

theorem cache_transfer {r c src fac : ℕ} {o s t : MachineState}
    (h : Cache r c src fac o s) (hf : ∀ i,Protected i → t.indices i=s.indices i) :
    Cache r c src fac o t := by
  constructor
  · exact inputs_transfer h.inputs hf
  · intro d i hm
    exact (hf d (cacheMap_bounds (d,i) hm).1).trans (h.saved d i hm)
  · exact (hf 125090 (by unfold Protected; decide)).trans h.zero
  · exact (hf 125092 (by unfold Protected; decide)).trans h.two
  · exact (hf 125004 (by unfold Protected; decide)).trans h.product
  · exact (hf 125005 (by unfold Protected; decide)).trans h.twice_product
  · exact (hf 125006 (by unfold Protected; decide)).trans h.twice_cols
  · exact (hf 125007 (by unfold Protected; decide)).trans h.twice_rows
  · exact (hf 125020 (by unfold Protected; decide)).trans h.temporary
  · exact (hf 125021 (by unfold Protected; decide)).trans h.temporary_end
  · exact (hf 125022 (by unfold Protected; decide)).trans h.output
  · exact (hf 125023 (by unfold Protected; decide)).trans h.finish

theorem frame_extend {r c : ℕ} {o s t : MachineState} (h : Frame r c o s)
    (hm : ∀ a,a < o.indices 31 ∨ endBase r c (o.indices 31) ≤ a → t.memory a=s.memory a)
    (hi : ∀ i,Outside i → t.indices i=s.indices i)
    (hr : ∀ i,10 ≤ i → t.registers i=s.registers i) : Frame r c o t :=
  ⟨fun a ha=>(hm a ha).trans (h.memory a ha),
   fun i hb=>(hi i hb).trans (h.indices i hb),fun i hb=>(hr i hb).trans (h.reals i hb)⟩

end NLARootStoredColumnDivision
end
