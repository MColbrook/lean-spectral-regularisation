module


public import SpectralRegularisation.Implementation.RootAssemblyParentLabelOrderWork
public import SpectralRegularisation.Implementation.RootAssemblySpectrumRetainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLARootAssemblyGridCompact NLARootAssemblyGridOrigin NLARootAssemblyRetainedLabels

theorem packed_labels {m:ℕ} (g:MachineState) (p:MachineState) (s:MachineState) (a:ℕ)
    (e:Fin m ↪ Fin (g.indices 0)) (mono:StrictMono e)
    (range:∀ k,(∃ i,e i=k) ↔ score g k≤(g.registers 114001)^2)
    (len:(NLARootAssemblyGridCompact.kept g (g.indices 0)).length=m)
    (packed:Packed s.memory p.memory a (fun i:Fin (g.indices 0)=>old g i) (NLARootAssemblyGridCompact.kept g (g.indices 0))) :
    ∀ i:Fin m,readComplex p.memory a i=old g (e i):=by
  subst m
  let lab:=embed (score g) ((g.registers 114001)^2) (g.indices 0)
  obtain ⟨inc,labels⟩:=embedding_spec (score g) ((g.registers 114001)^2) (g.indices 0)
  have both:e=lab:=equal_labels e lab mono inc (by
    intro k
    exact (range k).trans ((and_iff_right k.isLt).symm.trans (labels k).symm))
  intro i
  rw [both]
  exact packed.data i i.isLt

end NLARootAssemblySpectrumWrite
end
