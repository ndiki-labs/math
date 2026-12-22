module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r356 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,507499526160⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready356 : r356.valid (C28ChordBounds.chord 10141282173668599869707632508930)=true :=
  C28LongCover.complete r356 (C28ChordBounds.chord 10141282173668599869707632508930) (by decide +kernel) (C28LongCover.check_sound r356 (by decide +kernel))
theorem value356 : Target.{u} 7 10141282173668599869707632508930 10141436917354120178045119889646 :=
  C28LongNumeric.leaf r356 (by decide) (by decide) ready356 (by decide +kernel) (by decide +kernel)
private def r357 : Rule 7 := ⟨1,1985229328,5,344592,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31710205056⟩,⟨(0,5),31710201216⟩,⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,4),31762711056⟩,⟨(2,5),31717671696⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready357 : r357.valid (C28ChordBounds.chord 10141282173668599869707633033218)=true :=
  C28LongCover.complete r357 (C28ChordBounds.chord 10141282173668599869707633033218) (by decide +kernel) (C28LongCover.check_sound r357 (by decide +kernel))
theorem value357 : Target.{u} 7 10141282173668599869707633033218 10141436917354120178045120413934 :=
  C28LongNumeric.leaf r357 (by decide) (by decide) ready357 (by decide +kernel) (by decide +kernel)
private def r358 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813091856⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(4,7),32282862096⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready358 : r358.valid (C28ChordBounds.chord 10141282173668599869776351985666)=true :=
  C28LongCover.complete r358 (C28ChordBounds.chord 10141282173668599869776351985666) (by decide +kernel) (C28LongCover.check_sound r358 (by decide +kernel))
theorem value358 : Target.{u} 7 10141282173668599869776351985666 10141436917354120178113839890670 :=
  C28LongNumeric.leaf r358 (by decide) (by decide) ready358 (by decide +kernel) (by decide +kernel)
private def r359 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,4),31694476416⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31712430096⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,3),(2,5),2,507117912960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready359 : r359.valid (C28ChordBounds.chord 10141282173668599869707636703234)=true :=
  C28LongCover.complete r359 (C28ChordBounds.chord 10141282173668599869707636703234) (by decide +kernel) (C28LongCover.check_sound r359 (by decide +kernel))
theorem value359 : Target.{u} 7 10141282173668599869707636703234 10141436917354120178113844084974 :=
  C28LongNumeric.leaf r359 (by decide) (by decide) ready359 (by decide +kernel) (by decide +kernel)
private def r360 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready360 : r360.valid (C28ChordBounds.chord 10141282176029774103943200374786)=true :=
  C28LongCover.complete r360 (C28ChordBounds.chord 10141282176029774103943200374786) (by decide +kernel) (C28LongCover.check_sound r360 (by decide +kernel))
theorem value360 : Target.{u} 7 10141282176029774103943200374786 10141436919715294412211972473070 :=
  C28LongNumeric.leaf r360 (by decide) (by decide) ready360 (by decide +kernel) (by decide +kernel)
private def r361 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31228835856⟩,⟨(1,4),31761582096⟩,⟨(1,5),31712368656⟩,⟨(1,6),31191296016⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready361 : r361.valid (C28ChordBounds.chord 10141282176029774104080639328258)=true :=
  C28LongCover.complete r361 (C28ChordBounds.chord 10141282176029774104080639328258) (by decide +kernel) (C28LongCover.check_sound r361 (by decide +kernel))
theorem value361 : Target.{u} 7 10141282176029774104080639328258 10141436919715294412349411426542 :=
  C28LongNumeric.leaf r361 (by decide) (by decide) ready361 (by decide +kernel) (by decide +kernel)
private def r362 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,4),31712430096⟩,⟨(1,6),31225702416⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready362 : r362.valid (C28ChordBounds.chord 10141282176029783111142455115778)=true :=
  C28LongCover.complete r362 (C28ChordBounds.chord 10141282176029783111142455115778) (by decide +kernel) (C28LongCover.check_sound r362 (by decide +kernel))
theorem value362 : Target.{u} 7 10141282176029783111142455115778 10141436919715303419548666167534 :=
  C28LongNumeric.leaf r362 (by decide) (by decide) ready362 (by decide +kernel) (by decide +kernel)
private def r363 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(2,6),31229223696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩,⟨[⟨(1,6),1951802128,1,4⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready363 : r363.valid (C28ChordBounds.chord 10141282176029774103943200899074)=true :=
  C28LongCover.complete r363 (C28ChordBounds.chord 10141282176029774103943200899074) (by decide +kernel) (C28LongCover.check_sound r363 (by decide +kernel))
theorem value363 : Target.{u} 7 10141282176029774103943200899074 10141436919715303419548666691822 :=
  C28LongNumeric.leaf r363 (by decide) (by decide) ready363 (by decide +kernel) (by decide +kernel)
private def r364 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),30910269456⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,6),1933926928,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,6),(2,5),2,495088461840⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready364 : r364.valid (C28ChordBounds.chord 10141282173668626891305396731906)=true :=
  C28LongCover.complete r364 (C28ChordBounds.chord 10141282173668626891305396731906) (by decide +kernel) (C28LongCover.check_sound r364 (by decide +kernel))
theorem value364 : Target.{u} 7 10141282173668626891305396731906 10141436919715339448345685655790 :=
  C28LongNumeric.leaf r364 (by decide) (by decide) ready364 (by decide +kernel) (by decide +kernel)
private def r365 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready365 : r365.valid (C28ChordBounds.chord 10141282173668590862233501958146)=true :=
  C28LongCover.complete r365 (C28ChordBounds.chord 10141282173668590862233501958146) (by decide +kernel) (C28LongCover.check_sound r365 (by decide +kernel))
theorem value365 : Target.{u} 7 10141282173668590862233501958146 10141436917354156206567263043810 :=
  C28LongNumeric.leaf r365 (by decide) (by decide) ready365 (by decide +kernel) (by decide +kernel)
private def r366 : Rule 7 := ⟨1,1985229328,5,410400,0,6,[⟨(0,4),31760462976⟩,⟨(0,6),31191029376⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,2),(4,6),1,31830905472⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),2,508167799680⟩]⟩]⟩
private theorem ready366 : r366.valid (C28ChordBounds.chord 10141282176029774103668324564994)=true :=
  C28LongCover.complete r366 (C28ChordBounds.chord 10141282176029774103668324564994) (by decide +kernel) (C28LongCover.check_sound r366 (by decide +kernel))
theorem value366 : Target.{u} 7 10141282176029774103668324564994 10141436919715339448002085650658 :=
  C28LongNumeric.leaf r366 (by decide) (by decide) ready366 (by decide +kernel) (by decide +kernel)
private def r367 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31760859936⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),2,508167799680⟩]⟩]⟩
private theorem ready367 : r367.valid (C28ChordBounds.chord 10141282173668590862233501958150)=true :=
  C28LongCover.complete r367 (C28ChordBounds.chord 10141282173668590862233501958150) (by decide +kernel) (C28LongCover.check_sound r367 (by decide +kernel))
theorem value367 : Target.{u} 7 10141282173668590862233501958150 10141436919715339448002085650662 :=
  C28LongNumeric.leaf r367 (by decide) (by decide) ready367 (by decide +kernel) (by decide +kernel)
private def r368 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31697678976⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready368 : r368.valid (C28ChordBounds.chord 10141282173668590862233506152450)=true :=
  C28LongCover.complete r368 (C28ChordBounds.chord 10141282173668590862233506152450) (by decide +kernel) (C28LongCover.check_sound r368 (by decide +kernel))
theorem value368 : Target.{u} 7 10141282173668590862233506152450 10141436919715339447452334031078 :=
  C28LongNumeric.leaf r368 (by decide) (by decide) ready368 (by decide +kernel) (by decide +kernel)
private def r369 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31697678976⟩,⟨(0,3),30625055616⟩,⟨(0,4),31760462976⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(1,5),1916032528,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready369 : r369.valid (C28ChordBounds.chord 10141282173668590862783261966338)=true :=
  C28LongCover.complete r369 (C28ChordBounds.chord 10141282173668590862783261966338) (by decide +kernel) (C28LongCover.check_sound r369 (by decide +kernel))
theorem value369 : Target.{u} 7 10141282173668590862783261966338 10141436919715339448002089844966 :=
  C28LongNumeric.leaf r369 (by decide) (by decide) ready369 (by decide +kernel) (by decide +kernel)
private def r370 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31760466816⟩,⟨(0,4),31760462976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,2),(1,4),2,508174807680⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready370 : r370.valid (C28ChordBounds.chord 10141282173668590862302221434882)=true :=
  C28LongCover.complete r370 (C28ChordBounds.chord 10141282173668590862302221434882) (by decide +kernel) (C28LongCover.check_sound r370 (by decide +kernel))
theorem value370 : Target.{u} 7 10141282173668590862302221434882 10141436919715303419273786163366 :=
  C28LongNumeric.leaf r370 (by decide) (by decide) ready370 (by decide +kernel) (by decide +kernel)
private def r371 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31812896016⟩,⟨(3,7),32266917216⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282645856⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready371 : r371.valid (C28ChordBounds.chord 10141282173668590862302221434946)=true :=
  C28LongCover.complete r371 (C28ChordBounds.chord 10141282173668590862302221434946) (by decide +kernel) (C28LongCover.check_sound r371 (by decide +kernel))
theorem value371 : Target.{u} 7 10141282173668590862302221434946 10141436919715303419273786163430 :=
  C28LongNumeric.leaf r371 (by decide) (by decide) ready371 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
