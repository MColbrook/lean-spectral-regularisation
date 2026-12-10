module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedRPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector

/-- Large L raises every source's base precision equally; the number of
different occupied levels is bounded by a logarithm in n alone. -/
theorem observed_group_count {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {a ready f:MachineState}
    (obs:RoundObservation p A base k a ready f) (flag:f.indices 114016=2) :
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    groupCount (orderedLevel lv)≤Nat.clog 2 (322*p.n)+1 :=by
  intro lv
  let lev:=orderedLevel lv
  let low:=Nat.clog 2 p.L
  let width:=Nat.clog 2 (322*p.n)
  let N:=groupCount lev
  have sum:(∑ i:Fin p.n,2^lev i)≤322*p.n*p.L:=((sorted_bit_mass lv).le).trans (observed_batch_precision obs flag).1
  have span(i:Fin p.n):low≤lev i ∧ lev i≤width+low:=by
    have lo:= (precision_bit_window p.L (weight ready (sortedPermutation lv i))).1
    change sharedBits p.L+_≤2^lev i at lo
    have L:p.L≤2^lev i:=by unfold sharedBits at lo;omega
    have high:2^lev i≤∑ j:Fin p.n,2^lev j:=Finset.single_le_sum (fun j _=>Nat.zero_le ((2:ℕ)^lev j)) (Finset.mem_univ i)
    have cu:322*p.n≤2^width:=Nat.le_pow_clog (by decide) _
    have du:p.L≤2^low:=Nat.le_pow_clog (by decide) _
    have pw:(2:ℕ)^lev i≤2^(width+low):=by rw [pow_add];exact (high.trans sum).trans (Nat.mul_le_mul cu du)
    refine ⟨Nat.clog_le_of_le_pow L,?_⟩
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw
  have window(g:Fin N):low≤groupLevel lev g ∧ groupLevel lev g≤width+low:=by
    let idx:=column lev g ⟨0,group_size_positive lev g⟩
    have eq:lev idx=groupLevel lev g:=column_level lev (ordered_level_antitone lv) g _
    rw [←eq];exact span idx
  let code:Fin N→Fin (width+1):=fun g=>⟨groupLevel lev g-low,by have:=window g;omega⟩
  have uniq:Function.Injective code:=by
    intro g h eq;apply (group_level_injective lev)
    have h1:=window g;have h2:=window h;have vals:=congrArg Fin.val eq
    change groupLevel lev g-low=groupLevel lev h-low at vals;omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code uniq
end NLARootBatch.ReferenceTransport
end
