module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPairBlockAddressesWork
public import SpectralRegularisation.Implementation.RootBatchMomentColumnPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators
structure MomentBlockPrefix (a:MachineState)(n q:ℕ)(U X:ℕ→ℕ→ℂ)(beta:ℕ)(f:MachineState):Prop where
  count:f.indices 192405=beta
  front:f.indices 31=a.indices 31+beta*(q*(4*n+2))
  indices:∀k,pairMomentIndexPrivate (some k)=false → k∉[192405,192406,192430,192431] → f.indices k=a.indices k
  registers:∀k,momentArenaRealPrivate (some k)=false → f.registers k=a.registers k
  outside:∀z,z<a.indices 31 → pairMomentReadSafe a z → f.memory z=a.memory z
  retained:∀z,z<a.indices 31 → (∀v,v<beta → ∀i,i<q → z≠momentBlockAddress a i v ∧ z≠momentBlockAddress a i v+1) → f.memory z=a.memory z
  done:∀v,v<beta → ∀i,i<q → NLAPolynomialDegree.readComplex f.memory (momentBlockAddress a i v) 0=
    (8:ℂ)*(∑z∈Finset.range n,star (U i z)*X v z)

def blockSourcePorts:List ℕ:=pairMomentSourceHeaders++[192100,192101]
theorem MomentBlockPrefix.source_header {a f:MachineState}{n q beta:ℕ}{U X:ℕ→ℕ→ℂ}
    (w:MomentBlockPrefix a n q U X beta f)(j:ℕ):
    ∀ k∈blockSourcePorts,(momentColumnState f j).indices k=(momentColumnState (momentBetaState a beta) j).indices k:=by
  intro k mem
  by_cases ca:k=192406
  · subst k;simp [momentColumnState]
  by_cases cb:k=192405
  · subst k;simpa [momentColumnState,momentBetaState,Function.update_apply] using w.count
  have safe:∀i∈blockSourcePorts,i≠192406 → i≠192405 → pairMomentIndexPrivate (some i)=false ∧ i∉[192405,192406,192430,192431]:=by
    decide +kernel
  obtain ⟨s1,s2⟩:=safe k mem ca cb
  simpa [momentColumnState,momentBetaState,Function.update_of_ne ca,Function.update_of_ne cb] using w.indices k s1 s2

theorem pair_safe_transport {a f:MachineState}{n:ℕ}{labels positions:ℕ→ℕ}(s:PairMomentSourceSafe a n labels positions)
    (ix:∀k∈blockSourcePorts,f.indices k=a.indices k):PairMomentSourceSafe f n labels positions:=by
  have read(i):pairMomentReadSafe f i ↔ pairMomentReadSafe a i:=by
    simp only [pairMomentReadSafe,ix 192100 (by decide),ix 192101 (by decide)]
  have fptr:fineMomentFeatureBase f=fineMomentFeatureBase a:=by
    simp only [fineMomentFeatureBase,ix 192300 (by decide),ix 190345 (by decide),ix 192407 (by decide),ix 190436 (by decide),ix 192408 (by decide)]
  have vptr:coarseMomentProductBase f=coarseMomentProductBase a:=by
    simp only [coarseMomentProductBase,coarseMomentFeatureId,ix 192200 (by decide),ix 192400 (by decide),ix 192407 (by decide),
      ix 192401 (by decide),ix 192408 (by decide),ix 192405 (by decide),ix 192201 (by decide),ix 192402 (by decide),ix 192403 (by decide)]
  constructor
  · intro i hi;rw [read,ix 190482 (by decide)];exact s.label i hi
  · intro i hi;rw [read,ix 192404 (by decide)];exact s.inverse i hi
  · intro i hi e he;rw [read,fptr,ix 192408 (by decide),ix 192406 (by decide)];exact s.feature i hi e he
  · intro i hi e he;rw [read,vptr];exact s.product i hi e he

theorem MomentBlockPrefix.operands {a f:MachineState}{n q b j:ℕ}{U X:ℕ→ℕ→ℂ}{labels positions:ℕ→ℕ}
    (w:MomentBlockPrefix a n q U X b f)
    (d:PairMomentOperands (momentColumnState (momentBetaState a b) j) n (U j) (X b) labels positions)
    (safe:PairMomentSourceSafe (momentColumnState (momentBetaState a b) j) n labels positions):
    PairMomentOperands (momentColumnState f j) n (U j) (X b) labels positions ∧ PairMomentSourceSafe (momentColumnState f j) n labels positions:=by
  have prop:=w.source_header j
  refine ⟨d.transport_readonly safe (fun k hk=>prop k (List.mem_append_left _ hk)) ?_ ?_,pair_safe_transport safe prop⟩
  · change a.indices 31≤f.indices 31;rw [w.front];omega
  · intro z hz ok
    apply w.outside z hz
    simpa [pairMomentReadSafe,momentColumnState,momentBetaState,Function.update_apply] using ok
end NLARootBatch.MomentConstruction
end
