module
import all Erdos556External.NucleusCutPaths
import all Erdos556External.CliqueKernelPaths

/-! Christian Hissibini, private. Prescribed green paths through the
actual cut when its missing edges all meet one vertex. -/
namespace Erdos556External.C13NearCliqueCutPaths

open Erdos556
set_option autoImplicit false

def On {N k : Nat} (G : RamseyC9.Graph N) (x y : Fin N) (A B : List (Fin N)) :=
  { p : G.SimplePath k x y // ∀ i,p.vertex i∈A ∨ p.vertex i∈B }

theorem same_complete {N k : Nat} (G : RamseyC9.Graph N)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup) (positive : 1≤k)
    (roomA : k+1≤A.length) (roomB : k≤B.length)
    (apart : ∀ x∈A,∀ y∈B,x≠y) (cut : ∀ x∈A,∀ y∈B,G.Adj x y)
    {x y : Fin N} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
    Nonempty (On (k:=2*k) G x y A B) := by
  obtain ⟨i,hi,eqi⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,eqj⟩ := List.getElem_of_mem hy
  let labelA := Erdos556External.BoolDomainTransport.label A
  let labelB := Erdos556External.BoolDomainTransport.label B
  have atX : labelA ⟨i,hi⟩=x := eqi
  have atY : labelA ⟨j,hj⟩=y := eqj
  have distinct : (⟨i,hi⟩ : Fin A.length)≠⟨j,hj⟩ := fun eq=>
    ne (atX.symm.trans ((congrArg labelA eq).trans atY))
  obtain ⟨p,inCore⟩ := NucleusCutPaths.same_side G positive roomA roomB labelA labelB
    (Erdos556External.BoolDomainTransport.label_injective A aND)
    (Erdos556External.BoolDomainTransport.label_injective B bND)
    (fun i j=>apart _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
    (fun i j=>cut _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)) _ _ distinct
  rw [←atX,←atY]
  exact ⟨⟨p,fun k=>(inCore k).imp (fun ⟨i,atI⟩=>atI.symm ▸ List.getElem_mem i.isLt)
    (fun ⟨i,atI⟩=>atI.symm ▸ List.getElem_mem i.isLt)⟩⟩

theorem opposite_complete {N k : Nat} (G : RamseyC9.Graph N)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup) (positive : 1≤k)
    (roomA : k+1≤A.length) (roomB : k+1≤B.length)
    (apart : ∀ x∈A,∀ y∈B,x≠y) (cut : ∀ x∈A,∀ y∈B,G.Adj x y)
    {x y : Fin N} (hx : x∈A) (hy : y∈B) :
    Nonempty (On (k:=2*k+1) G x y A B) := by
  obtain ⟨i,hi,eqi⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,eqj⟩ := List.getElem_of_mem hy
  let labelA := Erdos556External.BoolDomainTransport.label A
  let labelB := Erdos556External.BoolDomainTransport.label B
  have atX : labelA ⟨i,hi⟩=x := eqi
  have atY : labelB ⟨j,hj⟩=y := eqj
  obtain ⟨p,inCore⟩ := NucleusCutPaths.opposite_sides G positive roomA roomB labelA labelB
    (Erdos556External.BoolDomainTransport.label_injective A aND)
    (Erdos556External.BoolDomainTransport.label_injective B bND)
    (fun i j=>apart _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
    (fun i j=>cut _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)) ⟨i,hi⟩ ⟨j,hj⟩
  rw [←atX,←atY]
  exact ⟨⟨p,fun k=>(inCore k).imp (fun ⟨i,atI⟩=>atI.symm ▸ List.getElem_mem i.isLt)
    (fun ⟨i,atI⟩=>atI.symm ▸ List.getElem_mem i.isLt)⟩⟩

def push {N k : Nat} {G : RamseyC9.Graph N} {x y z : Fin N}
    {A B : List (Fin N)} (P : On (k:=k) G x y A B)
    (outsideA : z∉A) (outsideB : z∉B) (edge : G.Adj y z) :
    On (k:=k+1) G x z (z::A) B := by
  let Q := P.val.snoc z (fun i eq=>(P.property i).elim
    (fun h=>outsideA (eq ▸ h)) (fun h=>outsideB (eq ▸ h))) edge
  refine ⟨Q,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inl (Q.last.symm ▸ List.mem_cons_self ..)
  | cast i =>
    have same : Q.vertex i.castSucc=P.val.vertex i := by
      change Fin.lastCases z P.val.vertex i.castSucc=P.val.vertex i
      exact Fin.lastCases_castSucc i
    rw [same]
    exact (P.property i).imp (List.mem_cons_of_mem _) id

def On.reverse {N k : Nat} {G : RamseyC9.Graph N} {x y : Fin N}
    {A B : List (Fin N)} (P : On (k:=k) G x y A B) :
    On (k:=k) G y x A B :=
  ⟨P.val.reverse,fun i=>P.property i.rev⟩

theorem actual_routes {N : Nat} (G : RamseyC9.Graph N) (e : Fin N)
    (L R : List (Fin N)) (lND : L.Nodup) (rND : R.Nodup)
    (freshL : e∉L) (freshR : e∉R) (spaceL : 6≤L.length) (spaceR : 6≤R.length)
    (apart : ∀ x∈L,∀ y∈R,x≠y) (cleanCut : ∀ x∈L,∀ y∈R,G.Adj x y)
    (reps : ∃ v∈R,∃ w∈R,v≠w ∧ G.Adj e v ∧ G.Adj e w) :
    (∀ x∈e::L,∀ y∈e::L,x≠y → Nonempty (On (k:=10) G x y (e::L) R)) ∧
    (∀ x∈R,∀ y∈R,x≠y → Nonempty (On (k:=10) G x y (e::L) R)) ∧
    (∀ x∈e::L,∀ y∈R,Nonempty (On (k:=11) G x y (e::L) R)) := by
  obtain ⟨v,hv,w,hw,vw,ev,ew⟩ := reps
  have revApart : ∀ y∈R,∀ x∈L,y≠x := fun y hy x hx=>(apart x hx y hy).symm
  have revCut : ∀ y∈R,∀ x∈L,G.Adj y x := fun y hy x hx=>G.symmetric (cleanCut x hx y hy)
  have inner {x y} (hx : x∈R) (hy : y∈R) (ne : x≠y) :
      Nonempty (On (k:=10) G x y L R) := by
    obtain ⟨p⟩ := same_complete (k:=5) G R L rND lND (by decide)
      spaceR (by omega) revApart revCut hx hy ne
    exact ⟨⟨p.val,fun i=>(p.property i).symm⟩⟩
  have lift {k x y} (p : On (k:=k) G x y L R) : On (k:=k) G x y (e::L) R :=
    ⟨p.val,fun i=>(p.property i).imp (List.mem_cons_of_mem _) id⟩
  have special (y : Fin N) (hy : y∈L) : Nonempty (On (k:=10) G y e (e::L) R) := by
    obtain ⟨p⟩ := opposite_complete (k:=4) G L R lND rND (by decide)
      (by omega) (by omega) apart cleanCut hy hv
    exact ⟨push p freshL freshR (G.symmetric ev)⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy ne
    rcases List.mem_cons.mp hx with ex|hx
    · subst x
      rcases List.mem_cons.mp hy with ey|hy
      · subst y
        exact (ne rfl).elim
      obtain ⟨p⟩ := special y hy
      exact ⟨On.reverse p⟩
    rcases List.mem_cons.mp hy with ey|hy
    · subst y
      exact special x hx
    obtain ⟨p⟩ := same_complete (k:=5) G L R lND rND (by decide)
      spaceL (by omega) apart cleanCut hx hy ne
    exact ⟨lift p⟩
  · intro x hx y hy ne
    obtain ⟨p⟩ := inner hx hy ne
    exact ⟨lift p⟩
  intro x hx y hy
  rcases List.mem_cons.mp hx with ex|hx
  · subst x
    have pick : ∃ u∈R,u≠y ∧ G.Adj u e := by
      by_cases same : v=y
      · exact ⟨w,hw,same ▸ vw.symm,G.symmetric ew⟩
      exact ⟨v,hv,same,G.symmetric ev⟩
    obtain ⟨u,hu,ne,edge⟩ := pick
    obtain ⟨p⟩ := inner hy hu ne.symm
    exact ⟨On.reverse (push p freshL freshR edge)⟩
  obtain ⟨p⟩ := opposite_complete (k:=5) G L R lND rND (by decide)
    spaceL spaceR apart cleanCut hx hy
  exact ⟨lift p⟩

#print axioms actual_routes
end Erdos556External.C13NearCliqueCutPaths
