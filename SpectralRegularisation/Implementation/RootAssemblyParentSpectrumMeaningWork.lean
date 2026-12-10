module


public import SpectralRegularisation.Implementation.RootAssemblyParentSpectrumMatchWork
public import SpectralRegularisation.Implementation.RootAssemblyPackedEigenLabelsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyGridOrigin NLARootAssemblyGridCompact NLARootAssemblyFirstStop NLARootLiteralFirstSelection NLARootLocalStagePotential

theorem transported_child {n d:ℕ} (a:ℕ) (sel f finish:MachineState) (c:Carried n sel (viewpoint a f))
    (h:Transport a f finish) (dim:(viewpoint a f).indices 114013=d) (j:Fin d) :
    let s:=viewpoint a finish
    readComplex s.memory (s.indices 150100+2*(d*d)) j.val=(response 0 a d f).eigenvalues j:=by
  intro s
  let old:=viewpoint a f
  have ptr:s.indices 150100=old.indices 150100:=h.indices _ (by decide) (by decide)
  have room:=c.room
  rw [dim] at room
  have frame (k:ℕ) (hk:k<2):s.memory (old.indices 150100+2*(d*d)+2*j.val+k)=old.memory (old.indices 150100+2*(d*d)+2*j.val+k):=by
    apply h.memory
    change old.indices 150100+2*(d*d)+2*j.val+k<old.indices 31
    change old.indices 150100+2*(d*d)+2*d≤old.indices 31 at room
    have lt:=j.isLt
    omega
  rw [ptr]
  have same:readComplex s.memory (old.indices 150100+2*(d*d)) j.val=readComplex old.memory (old.indices 150100+2*(d*d)) j.val:=
    congrArg₂ Complex.mk (by simpa using frame 0 (by decide)) (frame 1 (by decide))
  exact same.trans (by simpa [NLARootAssemblyGridRadius.childValue,NLARootAssemblyGridOrigin.restored,old] using packet_eigen a d f j)

theorem aligned_prefix {n m:ℕ} {sel g:MachineState} (mat:Matched n sel g) (e:Fin m ↪ Fin n)
    (mono:StrictMono e) (range:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (len:(kept g (g.indices 0)).length=m) (f:MachineState) (a:ℕ)
    (dat:∀ j:Fin (kept g (g.indices 0)).length,readComplex f.memory a j.val=old g ((kept g (g.indices 0)).get j)) :
    ∀ i:Fin m,readComplex f.memory a i.val=nodes n sel (e i):=by
  have dim:=mat.dimension
  subst n
  subst m
  let lab:=NLARootAssemblyRetainedLabels.embed (score g) ((g.registers 114001)^2) (g.indices 0)
  obtain ⟨inc,labels⟩:=NLARootAssemblyRetainedLabels.embedding_spec (score g) ((g.registers 114001)^2) (g.indices 0)
  have both:e=lab:=equal_labels e lab mono inc (by
    intro k
    have scores:score g k=scoreWord sel k:=mat.scores k
    exact (range k).trans (by rw [←scores,←mat.cutoff];exact (and_iff_right k.isLt).symm.trans (labels k).symm))
  intro i
  rw [both]
  exact (dat i).trans (mat.nodes (lab i))

end NLARootAssemblySpectrumWrite
end
