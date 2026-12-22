module
import all C13Order44PurePentagons

/-! Christian Hissibini, private. Split the actual deletion chain at the
first rim whose length differs from five, preserving the terminal label. -/
namespace Erdos556External.C13ChainPrefix

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior C13TerminalChain
set_option autoImplicit false

theorem split {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) :
    ∀ first last : List Nat,lengths=first++last →
      ∃ k : Nat,∃ headLabel : Fin k ↪ Fin n,∃ suffix : Fin m ↪ Fin k,
        Chain G k headLabel first ∧
        Chain (G.induced headLabel headLabel.injective) m suffix last ∧ suffix.trans headLabel=label := by
  induction chain with
  | @stop n G =>
    intro first last equal
    have empty := List.append_eq_nil_iff.mp equal.symm
    obtain ⟨rfl,rfl⟩ := empty
    let identity := Function.Embedding.refl (Fin n)
    exact ⟨n,identity,identity,Chain.stop G,Chain.stop _,rfl⟩
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    intro first last equal
    cases first with
    | nil =>
      have same : k::lengths=last := by simpa using equal
      let identity := Function.Embedding.refl (Fin n)
      exact ⟨n,identity,label.trans E.label,Chain.stop G,same ▸ Chain.cut E odd large shorter edges rest,rfl⟩
    | cons x xs =>
      obtain ⟨rfl,equalRest⟩ := List.cons.inj equal
      obtain ⟨u,A,B,H,J,labels⟩ := ih xs last equalRest
      have physical : Chain G u (A.trans E.label) (k::xs) := Chain.cut E odd large shorter edges H
      refine ⟨u,A.trans E.label,B,physical,J,?_⟩
      apply Function.Embedding.ext
      intro vertex
      change E.label (A (B vertex))=E.label (label vertex)
      exact congrArg E.label (DFunLike.congr_fun labels vertex)

#print axioms split
end Erdos556External.C13ChainPrefix
