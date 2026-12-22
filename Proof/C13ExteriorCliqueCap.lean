module
import all C13ExtendedGreenCut

/-! Christian Hissibini, private. Bound the blue clique in the strong
green-contact class of either asymmetric stable kernel at nine. -/
namespace Erdos556External.C13ExteriorCliqueCap

open Erdos556 CommonNeighbourPools C13NearCutExterior
set_option autoImplicit false

private theorem two_cross_edges (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (B : List (Fin 49)) (nd : B.Nodup) (room : 11≤B.length)
    (clique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    {u v x y : Fin 49} (hu : u∈B) (hv : v∈B) (uv : u≠v)
    (xOut : x∉B) (yOut : y∉B) (xy : x≠y)
    (xu : colour x u=blue) (yv : colour y v=blue) (yx : colour y x=blue) :
    MonochromaticCycle 13 colour := by
  let G := RamseyC9.colourGraph colour symm blue
  let lab := BoolDomainTransport.label B
  have injective := BoolDomainTransport.label_injective B nd
  obtain ⟨i,hi,eqi⟩ := List.getElem_of_mem hu
  obtain ⟨j,hj,eqj⟩ := List.getElem_of_mem hv
  let a : Fin B.length := ⟨i,hi⟩
  let b : Fin B.length := ⟨j,hj⟩
  have atU : lab a=u := eqi
  have atV : lab b=v := eqj
  have distinct : a≠b := fun eq=>uv (atU.symm.trans ((congrArg lab eq).trans atV))
  have inner (i j : Fin B.length) (ne : i≠j) : G.Adj (lab i) (lab j) :=
    ⟨fun eq=>ne (injective eq),clique _ (List.getElem_mem _) _ (List.getElem_mem _) (fun eq=>ne (injective eq))⟩
  obtain ⟨P,support⟩ := G.clique_paths (length:=10) lab injective inner a b distinct (by decide) room
  have outside (z : Fin 49) (out : z∉B) (k : Fin 11) : P.vertex k≠z := by
    intro eq
    obtain ⟨t,tEq⟩ := support k
    exact out ((tEq.symm.trans eq) ▸ (List.getElem_mem t.isLt))
  let Q := P.snoc y (outside y yOut) (show G.Adj (lab b) y from by
    rw [atV]
    exact ⟨fun eq=>yOut (eq ▸ hv),(symm v y).trans yv⟩)
  have qFresh (k : Fin 12) : Q.vertex k≠x := by
    induction k using Fin.lastCases with
    | last => rw [Q.last];exact xy.symm
    | cast k =>
      change Fin.lastCases y P.vertex k.castSucc≠x
      rw [Fin.lastCases_castSucc]
      exact outside x xOut k
  let W := Q.snoc x qFresh (show G.Adj y x from ⟨xy.symm,yx⟩)
  have closing : G.Adj x (lab a) := by rw [atU];exact ⟨fun eq=>xOut (eq.symm ▸ hu),xu⟩
  exact ⟨W.vertex,W.injective,blue,fun k=>(G.cycle_embedding_of_closed_path W closing k).2⟩

theorem bound (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (B V : List (Fin 49)) (bND : B.Nodup) (vND : V.Nodup)
    (bSize : 11≤B.length ∧ B.length≤12)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (vClique : ∀ x∈V,∀ y∈V,x≠y → colour x y=blue)
    (outside : ∀ v∈V,v∉B) (noGreen : ∀ v∈V,∀ b∈B,colour v b≠green)
    (blueCap : ∀ v∈V,(neighbours B colour blue v).length≤1)
    (avoid : ¬MonochromaticCycle 13 colour) : V.length≤9 := by
  classical
  by_contra! large
  let D := V.take 10
  have dSize : D.length=10 := by simp [D,Nat.min_eq_left (show 10≤V.length by omega)]
  have inV : D⊆V := fun _ h=>List.mem_of_mem_take h
  have bUnique (x : Fin 49) (hx : x∈D) (u v : Fin 49) (hu : u∈B) (hv : v∈B)
      (xu : colour x u=blue) (xv : colour x v=blue) : u=v := by
    by_contra ne
    let Q := neighbours B colour blue x
    have both : ({u,v} : Finset (Fin 49))⊆Q.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|rest
      · exact List.mem_toFinset.mpr (by simp [Q,neighbours,hu,xu])
      obtain rfl := Finset.mem_singleton.mp rest
      exact List.mem_toFinset.mpr (by simp [Q,neighbours,hv,xv])
    have count := Finset.card_le_card both
    have ndQ : Q.Nodup := bND.filter _
    rw [List.toFinset_card_of_nodup ndQ] at count
    have two : ({u,v} : Finset (Fin 49)).card=2 := by simp [ne]
    rw [two] at count
    have cap := blueCap x (inV hx)
    change Q.length≤1 at cap
    omega
  have existsStock : ∃ B' : List (Fin 49),B'⊆B ∧ B'.Nodup ∧ (10≤B'.length ∧ B'.length≤12)
      ∧ ∀ x∈D,∀ y∈B',colour x y≠blue := by
    by_cases has : ∃ x∈D,∃ y∈B,colour x y=blue
    · obtain ⟨x,hx,u,hu,xu⟩ := has
      let B' := DistinctRepresentatives.available B [u]
      have bSub : B'⊆B := fun z hz=>((DistinctRepresentatives.mem_available z B [u]).mp hz).1
      have budget := DistinctRepresentatives.available_budget B [u] bND
      change B.length≤B'.length+1 at budget
      have nd : B'.Nodup := bND.filter _
      refine ⟨B',bSub,nd,⟨by omega, (nd.length_le_of_subset bSub).trans bSize.2⟩,?_⟩
      intro y hy v hv yv
      have vu : v≠u := fun eq=>((DistinctRepresentatives.mem_available v B [u]).mp hv).2 (by simp [eq])
      have xy : x≠y := fun eq=>vu (bUnique x hx v u (bSub hv) hu (eq.symm ▸ yv) xu)
      exact avoid (two_cross_edges colour symm blue B bND bSize.1 bClique hu (bSub hv) vu.symm
        (outside x (inV hx)) (outside y (inV hy)) xy xu yv (vClique y (inV hy) x (inV hx) xy.symm))
    push Not at has
    exact ⟨B,fun _ h=>h,bND,⟨by omega,bSize.2⟩,has⟩
  obtain ⟨B',sub,nd,fit,cutFree⟩ := existsStock
  apply avoid
  refine C13BalancedKernel.cycle_of_complete_cut (by decide) colour symm green red blue rg.symm gb rb
    D B' vND.take nd (fun x hx y hy eq=>outside x (inV hx) (eq.symm ▸ sub hy))
    (by omega) fit (fun x hx y hy ne=>vClique x (inV hx) y (inV hy) ne)
    (fun x hx y hy ne=>bClique x (sub hx) y (sub hy) ne) ?_
  intro x hx y hy
  rcases CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb with h|h|h
  · exact h
  · exact (noGreen x (inV hx) y (sub hy) h).elim
  exact (cutFree x hx y hy h).elim

#print axioms bound

end Erdos556External.C13ExteriorCliqueCap
