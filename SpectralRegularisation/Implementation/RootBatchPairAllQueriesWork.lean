module

public import SpectralRegularisation.Implementation.RootBatchPairQueryProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1150000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAccuracy
  NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLAGeneralRectangularProductWords
def allPairQueries:=code 187208 187200 187210 onePairQuery
def queryTariff (r s:ℕ):ℕ:=100*(r+1)*(s+1)+30
theorem advance_pair_row {n r s j:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {a b:MachineState}
    (entry:PairTableScene D z pick a) (next:j<n) (cursor:b.indices 187208=j) (count:b.indices 187200=n) (one:b.indices 187210=1)
    (p:PairProgress D z pick a b j):
    ∃ t f,execute allPairQueries t {b with pc:=1}=some f ∧ j*queryTariff r s+t+2≤(j+1)*queryTariff r s ∧
      allPairQueries[f.pc]?=some (.indexAdd 187208 187208 187210 0) ∧ f.indices 187208=j ∧ f.indices 187200=n ∧ f.indices 187210=1 ∧
      PairProgress D z pick a (countedLoopBump f 187208 187210 0) (j+1):=by
  let c:={b with pc:=0}
  have p0:PairProgress D z pick a c j:=⟨p.cursor,p.keep,p.old,p.words⟩
  have g:=p0.scene entry
  obtain ⟨v,h,go,halt,time,word,bump,mem,idx,rr⟩:=hardware_pair_query rfl g ⟨j,next⟩ p.cursor
  obtain ⟨run,stop⟩:=kernel_execute 187208 187200 187210 onePairQuery {b with pc:=1} h rfl v go halt
  have base:c.indices 187206=a.indices 187206:=p0.keep _ (by decide)
  have front:c.indices 31=a.indices 31:=p0.keep _ (by decide)
  rw [base] at word
  change ∀ x,x<c.indices 31 → (x<c.indices 187206+2*j ∨ c.indices 187206+2*j+2≤x) → h.memory x=c.memory x at mem
  rw [front,base] at mem
  refine ⟨_,_,run,?_,stop,(idx _ (by decide) (by decide)).trans cursor,(idx _ (by decide) (by decide)).trans count,
    (idx _ (by decide) (by decide)).trans one,⟨?_,?_,?_,?_⟩⟩
  · rw [Nat.add_mul,one_mul];unfold queryTariff;omega
  · simpa [countedLoopBump,relocateState] using bump
  · intro k hk
    have diff:k≠187208:=by intro h;subst k;exact (by decide : 187208∉pairSourcePorts) hk
    have hk':h.indices k=c.indices k:=by
      by_cases low:k=31
      · subst k;exact pair_query_front go
      · apply idx
        · simp only [pairSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega
        · simp only [pairSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
          simp only [List.mem_cons,List.not_mem_nil,or_false];omega
    simpa [countedLoopBump,relocateState,Function.update_of_ne diff] using hk'.trans (p0.keep k hk)
  · intro w hw;change h.memory w=_
    exact (mem w (by have hit:=entry.arena;omega) (Or.inl (by omega))).trans (p0.old w hw)
  · intro i hi
    change NLAPolynomialDegree.readComplex h.memory (a.indices 187206) i.val=_
    by_cases last:i.val=j
    · have eq:i=⟨j,next⟩:=Fin.ext last;subst i;exact word
    · have pre:i.val<j:=by omega
      apply Eq.trans _ (p0.words i pre)
      apply read_prefix _ _ (a.indices 187206+2*j) _ _ (fun x hx=>mem x (by have hit:=entry.arena;omega) (Or.inl hx));omega
theorem evaluate_all_pair_queries {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    (a:MachineState) (pc:a.pc=0) (scene:PairTableScene D z pick a)
    (row:a.indices 187207=0) (start:a.indices 187208=0) (count:a.indices 187200=n) (one:a.indices 187210=1):
    ∃ t f,execute allPairQueries t a=some f ∧ Halted allPairQueries f ∧ t≤n*queryTariff r s+1 ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (a.indices 187206) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      f.indices 31=a.indices 31 ∧ f.indices 187206=a.indices 187206 ∧ ∀ x,x<a.indices 187206 → f.memory x=a.memory x:=by
  have body (j:ℕ) (b:MachineState) (lt:j<n) (_:b.pc=0) (ix:b.indices 187208=j)
      (cap:b.indices 187200=n) (unit:b.indices 187210=1) (progress:PairProgress D z pick a b j):=
    advance_pair_row scene lt ix cap unit progress
  obtain ⟨t,f,go,stop,_,_,_,data,cost⟩:=counted_by_cost allPairQueries 187208 187200 187210 0 1 (onePairQuery.length+1)
    n (fun j=>j*queryTariff r s) (by decide) (by decide) (guard_at ..) (fun j b=>PairProgress D z pick a b j)
    body n 0 a (by omega) pc start count one (initial_pair_progress D z pick a row)
  exact ⟨t,f,go,code_halted _ _ _ _ _ stop,by simpa using cost,fun i=>data.words i i.isLt,data.keep _ (by decide),data.keep _ (by decide),data.old⟩
end NLARootBatch.Pairing
end
