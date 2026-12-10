module

public import SpectralRegularisation.Implementation.RootBatchRecurrentRefreshOutsideTwoArenasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.FinalQ
theorem staged_thin_descriptor_frame {p:Parameters}{A base:CMatrix p.n}{j r l k G K F:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(matchW:D.W₀=physicalW p.n ref)
    (rwide:r≤k+1)(lwide:l≤k+1)(rsmall:r≤p.n)(lsmall:l≤p.n)(pc:s.pc=0)
    (order:s.indices 130800=p.n)(logAdr:s.indices 131202=G)(storedK:s.indices 107710=K)(num:NumeratorInputs D F s)
    (Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    CachedReferenceFactors lv D.X₀ D.W₀ s Q R U V q raw →
    SourceView p.n lv D.X₀ D.W₀ D.eigenvals (s.indices 180013) s → SignGroupDirectory levels s →
    s.indices 120002+2*p.n*p.n≤start → s.indices 120003+2*p.n*p.n≤start → s.indices 120004+2*p.n≤start →
    finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    finish≤s.indices 181212 → finish≤s.indices 181213 →
    ∀{t b},execute stagedCurrentGroups t s=some b → Halted stagedCurrentGroups b →
    ∀ x,s.indices 183040≤x → x<s.indices 31 →
      (∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → b.memory x=s.memory x:=by
  intro lv levels start finish cert view dirs oldX oldW oldZ normLow tableLow groupsLow rightLow newR newL total target trace hh x lo hx outside
  obtain ⟨v,a,run,stop,price,rows,dim,top,words,idx,re⟩:=
    staged_numerators_from_current_log D s pc order logAdr storedK num rsmall lsmall newR newL
  let b:MachineState:={a with pc:=0}
  have high(i:ℕ)(mem:i∈factorCachePorts):b.indices i=s.indices i:=by
    simp only [factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact idx _ (by decide) (by decide)
  have inds(i:ℕ)(mem:i∈factorAddressPorts):b.indices i=(atFactorDimension p.n s).indices i:=by
    by_cases h:i=178100
    · subst i;simpa [atFactorDimension] using dim
    · simp only [atFactorDimension,Function.update_of_ne h];apply high
      simp only [factorAddressPorts,factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢;omega
  have factor:ReferenceFactorDirectory lv D.X₀ D.W₀ b Q R U V q raw:=by
    apply cert.above_old_buffer inds (by simpa [atFactorDimension] using top.ge)
    intro i lo _;apply words;right;apply rightLow.trans;simpa [atFactorDimension] using lo
  have stable(i:ℕ)(mem:i∈[114003,114352,120002,120003,120004]):b.indices i=s.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact idx _ (by decide) (by decide)
  have gd:b.indices 180013=s.indices 180013:=high _ (by decide)
  have clean:SourceView p.n lv D.X₀ D.W₀ D.eigenvals (b.indices 180013) b:=by
    rw [gd];exact view.after_old_buffer_write (top.symm ▸ view.live) words oldX oldW oldZ normLow tableLow stable
  have record:SignGroupDirectory levels b:=by
    refine ⟨(high _ (by decide)).trans dirs.count,?_,?_⟩
    · change b.indices 180013+5*p.n≤a.indices 31;rw [gd,top];exact dirs.span
    · intro g;rw [gd];obtain ⟨a0,a1,a2,a3,a4⟩:=dirs.rows g
      exact ⟨(words _ (Or.inr (by omega))).trans a0,(words _ (Or.inr (by omega))).trans a1,
        (words _ (Or.inr (by omega))).trans a2,(words _ (Or.inr (by omega))).trans a3,(words _ (Or.inr (by omega))).trans a4⟩
  have nr:NumeratorInputs D finish b:=rows.transport (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨u,w,f,go,done,bill,reached,kept,tail,grow,held,outer⟩:=
    priced_current_group_sources obs flag D matchW rwide lwide rfl Q R U V q raw factor clean record nr ((high 183040 (by decide)).symm ▸ rightLow)
  have both:=execute_sequence recoverAndRefill bothThinSweeps s a f v (u+1+w) run stop go
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ trace both hh (halted_sequence _ _ _ done)).2
  rw [eq];change f.memory x=s.memory x
  apply (outer x (by change x<a.indices 31;omega) ?_).trans (words x (Or.inr (rightLow.trans lo)))
  intro side g i hi;rw [high 183041 (by decide),high 183040 (by decide)]
  exact outside side g i hi
end NLARootBatch.ReferenceStarter
end
