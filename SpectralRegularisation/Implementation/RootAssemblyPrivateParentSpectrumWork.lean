module


public import SpectralRegularisation.Implementation.RootAssemblyWriteParentSpectrumWork
public import SpectralRegularisation.Implementation.RootAssemblyParentSpectrumMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyPrivateDescent NLARootAssemblyGridOrigin NLARootAssemblyGridCompact NLARootAssemblyFirstStop NLARootLiteralFirstSelection NLARootLocalStagePotential

theorem private_spectrum {n m:ℕ} (a:ℕ) (sel f shifted:MachineState)
    {A:CMatrix n} {δ:ℝ} {seed:Program} {p:Parameters} (res:NLARootLiteralFirstSelection.Result n A δ seed p sel)
    (part:m+sel.indices 114013=n) (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (range:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (c:Carried n sel (viewpoint a f)) (h:Transport a f shifted)
    (cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words (n-m))
    (q:(viewpoint a shifted).registers 114001=(viewpoint a f).registers 114001) :
    let d:=n-m
    let dest:=base n d ((viewpoint a f).indices 150100)
    let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
    ∃ t last,execute (instructions 0 0 writeSpectrum) (3*t) {shifted with pc:=0}=some last ∧
      Halted (instructions 0 0 writeSpectrum) last ∧ t≤15*n+14*d+49 ∧ Transport a f last ∧
      last.registers (bank 0 8)=shifted.registers (bank 0 8) ∧ last.registers (bank 0 13)=shifted.registers (bank 0 13) ∧
      (∀ j:Fin m,readComplex (viewpoint a last).memory dest j.val=nodes n sel (e j)) ∧
      (∀ j:Fin d,readComplex (viewpoint a last).memory dest (m+j.val)=2*(response 0 a d f).eigenvalues j+z):=by
  intro d dest z
  let s:=viewpoint a shifted
  let g:=configured s
  have origDim:(viewpoint a f).indices 114013=d:=c.bad.trans (by dsimp [d];omega)
  have nn:s.indices 150082=n:=(h.indices _ (by decide) (by decide)).trans c.saved
  have dd:s.indices 114013=d:=(h.indices _ (by decide) (by decide)).trans origDim
  have pp:s.indices 150100=(viewpoint a f).indices 150100:=h.indices _ (by decide) (by decide)
  have atDest:base (s.indices 150082) (s.indices 114013) (s.indices 150100)=dest:=by rw [nn,dd,pp]
  have mat:=match_transported a sel f shifted c res.reference.nodes_span h q
  have count:=matched_count res mat
  let L:=kept g (g.indices 0)
  have len:L.length=m:=by change L.length+sel.indices 114013=n at count;omega
  obtain ⟨oldRoom,scoreRoom,front⟩:=match_source_room a sel f shifted c res.reference.nodes_span h cursor origDim
  obtain ⟨t,out,ex,halt,cost,parent,child,frame,idx,re,im⟩:=write_spectrum s oldRoom scoreRoom
    (by change L.length+s.indices 114013=s.indices 150082;rw [len,dd,nn];dsimp [d];omega)
  obtain ⟨last,el,hl,sim,_⟩:=run_private 0 a writeSpectrum {s with pc:=0} {shifted with pc:=0} out t
    (viewpoint_sim a shifted h.offset h.stride) ex halt
  have read (k j:ℕ):readComplex (viewpoint a last).memory k j=readComplex out.memory k j:=by
    apply congrArg₂ Complex.mk <;> simpa [viewpoint] using sim.memory _
  have retainedVals:=aligned_prefix mat e mono range len out _ parent
  refine ⟨t,last,el,hl,?_,?_,(sim.regs _).trans re,(sim.regs _).trans im,?_,?_⟩
  · rwa [nn,dd] at cost
  · refine ⟨by simpa using sim.offset,sim.stride,?_,?_⟩
    · intro j hj ne
      exact (sim.idx _).trans ((idx j hj).trans (h.indices j hj ne))
    · intro j hj
      have pre:=frame j (Or.inl (lt_of_lt_of_le hj front))
      exact (by simpa [viewpoint] using sim.memory j : (viewpoint a last).memory j=out.memory j) |>.trans (pre.trans (h.memory j hj))
  · intro j
    rw [read,←atDest]
    exact retainedVals j
  · intro j
    rw [read,←atDest]
    have tail:=child ⟨j.val,by rw [dd];exact j.isLt⟩
    change readComplex out.memory _ (L.length+j.val)=2*readComplex s.memory _ j.val+_ at tail
    rw [len,dd] at tail
    rw [dd]
    exact tail.trans (congrArg (fun w:ℂ=>2*w+z) (transported_child a sel f shifted c h origDim j))

end NLARootAssemblySpectrumWrite
end
