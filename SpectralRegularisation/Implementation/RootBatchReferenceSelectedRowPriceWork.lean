module

public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedSchedulePriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedGroupCountWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRowFromFrozenPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator


def selectedRowPrice (n L b w front:ℕ):ℕ:=
  let lim:=max front (26*(322*n*L)+n)
  (Nat.clog 2 (322*n)+1)*(15*(11*Nat.clog 2 (lim+1)+17)+43+400*(w+1)^2)+
  9000*(322*n*L)+15*(11*Nat.clog 2 (max front (26*b+n)+1)+17)+basisProductCost n b+20*n+123

theorem final_table_word_bound {n b addr B:ℕ} {mem:ℕ → ℝ} {q:ℕ → ℕ} {Q:Bool → ℕ → ℕ → ℝ}
    (tail:FinalQRecord n b addr B mem q Q) (zero:∀ i,7 ≤ i → q i=0) (i:ℕ) :
    q i≤max B (26*b+n):=by
  have x0:=tail.width
  have x1:=tail.height
  have x2:=tail.bits
  have x3:=tail.columns false
  have x4:=tail.columns true
  have x5:=tail.biases false
  have x6:=tail.biases true
  simp only [Bool.false_eq_true,ite_false,ite_true] at x3 x4 x5 x6
  rcases Nat.lt_or_ge i 7 with small | large
  · interval_cases i <;> omega
  · rw [zero _ large];omega

theorem observed_paper_row_price {p:Parameters} {A base:CMatrix p.n} {k r l floor b:ℕ} {orig ready sel:MachineState}
    (obs:RoundObservation p A base k orig ready sel) (flag:sel.indices 114016=2) (a:MachineState) (side:Bool)
    (D:SourceData p.n r l) (triangle:ℕ → ℕ → ℂ) (row:PaperRow p.n) (data:row.Inputs a side) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let c:=allocatedTarget a
    row.count=groupCount lev  →  row.bits=b  → 
    (∀ g:Fin (groupCount lev),(row.groups g.val).size=groupSize lev g ∧ (row.groups g.val).height=height lev g)  → 
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (c.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 31) c.memory ∧
      cachedR lev triangle g floor (a.indices 31) (c.indices 133001) c.memory)  → 
    FinalQRecord p.n b (c.indices 133001+21*groupCount lev) floor c.memory row.finalFields row.basis  → 
    floor≤a.indices 31  →  (∀ i,7 ≤ i → row.finalFields i=0)  → 
    row.cost (numeratorWidth side r l)≤selectedRowPrice p.n p.L b (numeratorWidth side r l) (a.indices 31) :=by
  intro levels lev c size bits shape source tail span zero
  have front:c.indices 132797=a.indices 31:=(allocated_target_layout a).2.2.2.1
  have book:=data.groups
  rw [size] at book
  have records:=observed_record_schedule obs flag c side D triangle row.groups row.fields book shape (by simpa only [front] using source)
  rw [front] at records
  have charge:=occupied_schedule_total lev row.groups row.fields (numeratorWidth side r l) _ shape records
  have mass:(∑ i:Fin p.n,2^lev i)≤322*p.n*p.L:=((sorted_bit_mass levels).le).trans (observed_batch_precision obs flag).1
  have count:groupCount lev≤Nat.clog 2 (322*p.n)+1:=observed_group_count obs flag
  have gcap:=Nat.mul_le_mul_right (15*(11*Nat.clog 2 (max (a.indices 31) (26*(322*p.n*p.L)+p.n)+1)+17)+43+400*(numeratorWidth side r l+1)^2) count
  have words:=directory_clock_le row.finalFields (max (a.indices 31) (26*b+p.n)) (fun u _=>(final_table_word_bound tail zero u.1).trans (max_le_max_right _ span))
  unfold PaperRow.cost selectedRowPrice;rw [size,bits];dsimp only
  omega
end NLARootBatch.ReferenceTransport
end
