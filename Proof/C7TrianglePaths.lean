module
import all C7ThetaRise
namespace Erdos556External.C7TrianglePaths
open C7ThetaTrace C7ThetaRules C7ThetaRise
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n}

theorem list_bad {p m : Nat} (bad : Avoid G p m)
    (l : List (Fin n)) (size : l.length=p) (once : l.Nodup) (a : Fin n)
    (check : ∀ i j : Fin p,arc m i.val j.val=true → G.Adj (l[i.val]?.getD a) (l[j.val]?.getD a)) : False := by
  apply bad (fun i=>l[i]?.getD a)
  · intro i j hi hj eq
    have le1 : i<l.length := by omega
    have le2 : j<l.length := by omega
    simp only [List.getElem?_eq_getElem le1,List.getElem?_eq_getElem le2,Option.getD_some] at eq
    exact once.getElem_inj.mp eq
  intro i j hi hj arc
  exact check ⟨i,hi⟩ ⟨j,hj⟩ arc

variable (bd : Floor G δ)
include bd

theorem path1 (a c b x y : Fin n)
    (once : [a,c,b,x,y].Nodup)
    (h01 : G.Adj a c)
    (h02 : G.Adj a b)
    (h04 : G.Adj a y)
    (h12 : G.Adj c b)
    (h23 : G.Adj b x)
    (h34 : G.Adj x y)
    : False := by
  have no : Avoid G 5 42501658634552912117782 := noThree bd
  refine list_bad no _ rfl once a ?_
  intro i j hit
  fin_cases i <;> fin_cases j
  · exact Bool.noConfusion (show false=true from hit)
  · exact h01
  · exact h02
  · exact Bool.noConfusion (show false=true from hit)
  · exact h04
  · exact G.symmetric h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h02
  · exact G.symmetric h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact h34
  · exact G.symmetric h04
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h34
  · exact Bool.noConfusion (show false=true from hit)

theorem path2 (a c b x u y : Fin n)
    (once : [a,c,b,x,u,y].Nodup)
    (h01 : G.Adj a c)
    (h02 : G.Adj a b)
    (h05 : G.Adj a y)
    (h12 : G.Adj c b)
    (h23 : G.Adj b x)
    (h34 : G.Adj x u)
    (h45 : G.Adj u y)
    : False := by
  have no : Avoid G 6 21045169562871068185198854182 := noFour bd
  refine list_bad no _ rfl once a ?_
  intro i j hit
  fin_cases i <;> fin_cases j
  · exact Bool.noConfusion (show false=true from hit)
  · exact h01
  · exact h02
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact h05
  · exact G.symmetric h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h02
  · exact G.symmetric h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact h45
  · exact G.symmetric h05
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h45
  · exact Bool.noConfusion (show false=true from hit)

theorem path3 (a c b x u v y : Fin n)
    (once : [a,c,b,x,u,v,y].Nodup)
    (h01 : G.Adj a c)
    (h06 : G.Adj a y)
    (h12 : G.Adj c b)
    (h23 : G.Adj b x)
    (h34 : G.Adj x u)
    (h45 : G.Adj u v)
    (h56 : G.Adj v y)
    : False := by
  have no : Avoid G 7 10709211306120119833869583803220034 := direct bd 1144132800 (by decide +kernel)
  refine list_bad no _ rfl once a ?_
  intro i j hit
  fin_cases i <;> fin_cases j
  · exact Bool.noConfusion (show false=true from hit)
  · exact h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact h06
  · exact G.symmetric h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact h45
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h45
  · exact Bool.noConfusion (show false=true from hit)
  · exact h56
  · exact G.symmetric h06
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h56
  · exact Bool.noConfusion (show false=true from hit)

theorem path4 (a b x u z v y : Fin n)
    (once : [a,b,x,u,z,v,y].Nodup)
    (h01 : G.Adj a b)
    (h06 : G.Adj a y)
    (h12 : G.Adj b x)
    (h23 : G.Adj x u)
    (h34 : G.Adj u z)
    (h45 : G.Adj z v)
    (h56 : G.Adj v y)
    : False := by
  have no : Avoid G 7 10709211306120119833869583803220034 := direct bd 1144132800 (by decide +kernel)
  refine list_bad no _ rfl once a ?_
  intro i j hit
  fin_cases i <;> fin_cases j
  · exact Bool.noConfusion (show false=true from hit)
  · exact h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact h06
  · exact G.symmetric h01
  · exact Bool.noConfusion (show false=true from hit)
  · exact h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h12
  · exact Bool.noConfusion (show false=true from hit)
  · exact h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h23
  · exact Bool.noConfusion (show false=true from hit)
  · exact h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h34
  · exact Bool.noConfusion (show false=true from hit)
  · exact h45
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h45
  · exact Bool.noConfusion (show false=true from hit)
  · exact h56
  · exact G.symmetric h06
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact Bool.noConfusion (show false=true from hit)
  · exact G.symmetric h56
  · exact Bool.noConfusion (show false=true from hit)

#print axioms path1
#print axioms path2
#print axioms path3
#print axioms path4
end Erdos556External.C7TrianglePaths
