module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork
public import SpectralRegularisation.Implementation.RootAssemblyRetainedSortedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualReferenceSelector NLARootAssemblyRetainedLabels NLARootAssemblyRetainedCollection
  NLARootSeedPhysicalGramVector
open scoped Matrix.Norms.L2Operator
/-- The cutoff and every score fed to the ordinary assembly collector are
the actual words of a rescan after an arbitrary number of corrections. -/
theorem round_collector_words {p:Parameters} {A base:CMatrix p.n} {j:ℕ}
    {b r f:MachineState} (h:RoundObservation p A base j b r f):
    f.indices 0=p.n ∧ f.registers 114001=r.registers 114001 ∧
    (∀ i:Fin p.n,values p.n (f.indices 114011) f i=score r i) ∧
    f.indices 114013=badCount r:=by
  let st:=h.result.cache.stable
  refine ⟨st.dimension.trans h.scan_dimension,st.reals _ (by decide),?_,st.bad⟩
  intro i
  have eq:=congrArg Complex.re (st.score_words i (lt_of_lt_of_eq i.isLt h.scan_dimension.symm))
  simpa only [values,st.score_pointer,NLAPolynomialDegree.readComplex,Complex.ofReal_re] using eq

/-- A fixed ordinary collector, from any returned rescan state, writes exactly
the retained columns in their original order. No initial-seed History or
postulated labels are required. -/
theorem round_collect {p:Parameters} {A base:CMatrix p.n} {j:ℕ}
    {b r f:MachineState} (h:RoundObservation p A base j b r f):
    let n:=p.n
    let q:=r.registers 114001
    let sc:=fun i:Fin n=>score r i
    let L:=labels sc (q^2) n
    let dst:=destBase n (f.indices 120002) (f.indices 114011) (f.indices 31)
    ∃ t o,execute collector t {f with pc:=0}=some o ∧ Halted collector o ∧
      t≤100*(n+1)^2 ∧ o.indices 150015=L.length ∧
      (∀ i:ℕ,∀ hi:i<L.length,∀ hn:i<n,
        matrixColumn n dst o.memory ⟨i,hn⟩=matrixColumn n (f.indices 120002) f.memory L[i]) ∧
      StrictMono (embed sc (q^2) n) ∧ (∀ k:Fin n,(∃ i,embed sc (q^2) n i=k) ↔ score r k≤q^2):=by
  intro n q sc L dst
  obtain ⟨nd,cut,eq,_⟩:=round_collector_words h
  obtain ⟨t,o,ex,hx,ct,out⟩:=gather {f with pc:=0} rfl
  have run:Outcome n (f.indices 120002) dst (f.indices 114011) (q^2) {f with pc:=0} o:=by
    simpa only [n,q,dst,nd,cut] using out
  have scoreEq:values n (f.indices 114011) {f with pc:=0}=sc:=funext eq
  have count:=run.count
  rw [scoreEq] at count
  have selected:=embedding_spec sc (q^2) n
  refine ⟨t,o,ex,hx,by simpa only [n,nd] using ct,count,?_,selected.1,?_⟩
  · intro i hi hn
    have hit:=run.columns i (by rwa [scoreEq]) hn
    simpa only [scoreEq] using hit
  · intro k
    simpa only [k.isLt,true_and] using selected.2 k
end NLARootIndividualReference
end
