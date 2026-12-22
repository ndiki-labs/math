module
public meta import Lean.PrivateName
import all C26Long8Cache6
import all C28Long8Cache3
import all C28Long8Cache7
import all C28Long8Cache9
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long8
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long8Cache12Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r508 : Rule 8 := ⟨1,36344967696,6,8803378,2,8,[⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(2,6),581584504080⟩,⟨(2,8),589002004080⟩,⟨(3,4),581519880720⟩,⟨(3,8),589250713200⟩,⟨(4,5),581524795920⟩,⟨(4,8),589536777840⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,4),(3,5),2,9304412557840⟩,⟨(2,4),(3,6),2,9305636554000⟩,⟨(3,5),(3,6),1,581602726928⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,6),(5,8),2,9505068062320⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready508 : r508.valid (C28ChordBounds.chord 1329238137067089541494669293783351426)=true :=
  C28LongCover.complete r508 (C28ChordBounds.chord 1329238137067089541494669293783351426) (by decide +kernel) (C28LongCover.check_sound r508 (by decide +kernel))
theorem value508 : Target.{u} 8 21 4 1329238137067089541494669293783351426 1329258419940924249735024559399371170 :=
  C24LongNumeric.leaf r508 (by decide) (by decide) (by decide) ready508 (by decide +kernel) (by decide +kernel)
private def r509 : Rule 8 := ⟨1,36344967696,6,6636048,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581516407440⟩,⟨(0,4),581516276880⟩,⟨(1,2),581519485200⟩,⟨(1,4),563204085360⟩,⟨(2,4),563867637360⟩,⟨(2,5),581524665360⟩,⟨(2,6),581584504080⟩,⟨(4,5),581524795920⟩,⟨(4,6),563199907440⟩,⟨(5,6),581587710480⟩],[⟨[⟨(0,5),35199932016,0,3⟩,⟨(1,6),35199932016,2,5⟩],[⟨(0,5),(1,6),2,9305602606480⟩]⟩,⟨[⟨(0,6),35199932016,0,2⟩],[]⟩,⟨[⟨(1,5),35199932016,3,5⟩],[]⟩]⟩
private theorem ready509 : r509.valid (C28ChordBounds.chord 1329238137067089541566726887821279362)=true :=
  C28LongCover.complete r509 (C28ChordBounds.chord 1329238137067089541566726887821279362) (by decide +kernel) (C28LongCover.check_sound r509 (by decide +kernel))
theorem value509 : Target.{u} 8 21 4 1329238137067089541566726887821279362 1329258419940924249807082153437299106 :=
  C24LongNumeric.leaf r509 (by decide) (by decide) (by decide) ready509 (by decide +kernel) (by decide +kernel)
private abbrev r510 : Rule 8 :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r297
private theorem ready510 : r510.valid (C28ChordBounds.chord 1329238137067089541494669431222304770)=true :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready297
theorem value510 : Target.{u} 8 21 4 1329238137067089541494669431222304770 1329258419940921888605826457544163746 :=
  C24LongNumeric.leaf r510 (by decide) (by decide) (by decide) ready510 (by decide +kernel) (by decide +kernel)
private def r512 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581516407440⟩,⟨(0,3),581519352720⟩,⟨(0,4),581516276880⟩,⟨(0,6),580946843280⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),580947110160⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,6),581586593040⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩]⟩
private theorem ready512 : r512.valid (C28ChordBounds.chord 1329238137067091902677910866044911618)=true :=
  C28LongCover.complete r512 (C28ChordBounds.chord 1329238137067091902677910866044911618) (by decide +kernel) (C28LongCover.check_sound r512 (by decide +kernel))
theorem value512 : Target.{u} 8 21 4 1329238137067091902677910866044911618 1329258419940924249807082290876252578 :=
  C24LongNumeric.leaf r512 (by decide) (by decide) (by decide) ready512 (by decide +kernel) (by decide +kernel)
private abbrev r513 : Rule 8 :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r298
private theorem ready513 : r513.valid (C28ChordBounds.chord 1329238137067089541494669293783351362)=true :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready298
theorem value513 : Target.{u} 8 21 4 1329238137067089541494669293783351362 1329258419786181744896409756513862114 :=
  C24LongNumeric.leaf r513 (by decide) (by decide) (by decide) ready513 (by decide +kernel) (by decide +kernel)
private def r514 : Rule 8 := ⟨1,36344967696,6,7750433,1,7,[⟨(1,2),581519485200⟩,⟨(1,6),581233154400⟩,⟨(1,7),582255592800⟩,⟨(2,3),581519512080⟩,⟨(2,6),581273007120⟩,⟨(2,7),582273471840⟩,⟨(3,4),581519880720⟩,⟨(3,6),581231065440⟩,⟨(3,7),582289016160⟩,⟨(4,6),581273137680⟩,⟨(4,7),582306895200⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready514 : r514.valid (C28ChordBounds.chord 1329238137221832046405341828145741890)=true :=
  C28LongCover.complete r514 (C28ChordBounds.chord 1329238137221832046405341828145741890) (by decide +kernel) (C28LongCover.check_sound r514 (by decide +kernel))
theorem value514 : Target.{u} 8 21 4 1329238137221832046405341828145741890 1329258419940924249807082290876252642 :=
  C24LongNumeric.leaf r514 (by decide) (by decide) (by decide) ready514 (by decide +kernel) (by decide +kernel)
private abbrev r515 : Rule 8 :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r299
private theorem ready515 : r515.valid (C28ChordBounds.chord 1329238137067089541494669843539165186)=true :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready299
theorem value515 : Target.{u} 8 21 4 1329238137067089541494669843539165186 1329258419940924249807082840632066530 :=
  C24LongNumeric.leaf r515 (by decide) (by decide) (by decide) ready515 (by decide +kernel) (by decide +kernel)
private abbrev r516 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.r262
private theorem ready516 : r516.valid (C28ChordBounds.chord 1329238137067089541494669293782302726)=true :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.ready262
theorem value516 : Target.{u} 8 21 4 1329238137067089541494669293782302726 1329258419940920708005199090620301798 :=
  C24LongNumeric.leaf r516 (by decide) (by decide) (by decide) ready516 (by decide +kernel) (by decide +kernel)
private def r517 : Rule 8 := ⟨1,36344967696,5,484129,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,6),581583586080⟩,⟨(1,7),582258934560⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(2,7),582273492240⟩,⟨(3,6),581585621280⟩,⟨(3,7),582291444000⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready517 : r517.valid (C28ChordBounds.chord 1329238137067090722086290011193606150)=true :=
  C28LongCover.complete r517 (C28ChordBounds.chord 1329238137067090722086290011193606150) (by decide +kernel) (C28LongCover.check_sound r517 (by decide +kernel))
theorem value517 : Target.{u} 8 21 4 1329238137067090722086290011193606150 1329258419940921888596819808031605222 :=
  C24LongNumeric.leaf r517 (by decide) (by decide) (by decide) ready517 (by decide +kernel) (by decide +kernel)
private def r518 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581516739360⟩,⟨(1,5),581486088480⟩,⟨(1,6),581583586080⟩,⟨(2,3),581519512080⟩,⟨(2,4),581484234000⟩,⟨(2,5),581486088720⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621280⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready518 : r518.valid (C28ChordBounds.chord 1329238137067089541512683692291784710)=true :=
  C28LongCover.complete r518 (C28ChordBounds.chord 1329238137067089541512683692291784710) (by decide +kernel) (C28LongCover.check_sound r518 (by decide +kernel))
theorem value518 : Target.{u} 8 21 4 1329238137067089541512683692291784710 1329258419940921888614834206541087206 :=
  C24LongNumeric.leaf r518 (by decide) (by decide) (by decide) ready518 (by decide +kernel) (by decide +kernel)
theorem value541 : Target.{u} 8 21 4 1329238137067089541512683692292308998 1329258419940923069215461573461279206 :=
  C24LongNumeric.leaf r518 (by decide) (by decide) (by decide) ready518 (by decide +kernel) (by decide +kernel)
theorem value584 : Target.{u} 8 21 4 1329238137067094263879166561936998406 1329258419940927791581944580541251958 :=
  C24LongNumeric.leaf r518 (by decide) (by decide) (by decide) ready518 (by decide +kernel) (by decide +kernel)
private abbrev r519 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.r267
private theorem ready519 : r519.valid (C28ChordBounds.chord 1329238137067089541494669293790691334)=true :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.ready267
theorem value519 : Target.{u} 8 21 4 1329238137067089541494669293790691334 1329258419940921888614834206549475814 :=
  C24LongNumeric.leaf r519 (by decide) (by decide) (by decide) ready519 (by decide +kernel) (by decide +kernel)
theorem value789 : Target.{u} 8 21 4 1329238137067089541494669293790691342 1329258419940920708032220619675009518 :=
  C24LongNumeric.leaf r519 (by decide) (by decide) (by decide) ready519 (by decide +kernel) (by decide +kernel)
private abbrev r520 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.r266
private theorem ready520 : r520.valid (C28ChordBounds.chord 1329238137067089541503676493037043718)=true :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.ready266
theorem value520 : Target.{u} 8 21 4 1329238137067089541503676493037043718 1329258419940921888623841405804216806 :=
  C24LongNumeric.leaf r520 (by decide) (by decide) (by decide) ready520 (by decide +kernel) (by decide +kernel)
private abbrev r521 : Rule 8 :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r306
private theorem ready521 : r521.valid (C28ChordBounds.chord 1329238137067089541494669293783351302)=true :=
  C24Long8Cache12Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready306
theorem value521 : Target.{u} 8 21 4 1329238137067089541494669293783351302 1329258419940921888623841405805265382 :=
  C24LongNumeric.leaf r521 (by decide) (by decide) (by decide) ready521 (by decide +kernel) (by decide +kernel)
private def r522 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,4),581516276880⟩,⟨(0,6),580946843280⟩,⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581516739360⟩,⟨(1,6),581583586080⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(4,6),36344967696,4,6⟩],[⟨(0,2),(4,6),1,581603496592⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(0,3),(2,4),2,9304260887440⟩]⟩]⟩
private theorem ready522 : r522.valid (C28ChordBounds.chord 1329238137067091902677910728604909574)=true :=
  C28LongCover.complete r522 (C28ChordBounds.chord 1329238137067091902677910728604909574) (by decide +kernel) (C28LongCover.check_sound r522 (by decide +kernel))
theorem value522 : Target.{u} 8 21 4 1329238137067091902677910728604909574 1329258419940924249807082840627872230 :=
  C24LongNumeric.leaf r522 (by decide) (by decide) (by decide) ready522 (by decide +kernel) (by decide +kernel)
private def r523 : Rule 8 := ⟨1,36344967696,7,124076833,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581516739360⟩,⟨(1,5),581457756960⟩,⟨(1,6),581583586080⟩,⟨(1,7),582259917600⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(2,7),582273488400⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621280⟩,⟨(3,7),582291382560⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(2,5),(4,6),2,9305653941520⟩,⟨(2,5),(4,7),2,9321205814800⟩,⟨(4,6),(4,7),1,582581899552⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready523 : r523.valid (C28ChordBounds.chord 1329238137067089541494669293786497030)=true :=
  C28LongCover.complete r523 (C28ChordBounds.chord 1329238137067089541494669293786497030) (by decide +kernel) (C28LongCover.check_sound r523 (by decide +kernel))
theorem value523 : Target.{u} 8 21 4 1329238137067089541494669293786497030 1329258419940924249807082840632066534 :=
  C24LongNumeric.leaf r523 (by decide) (by decide) (by decide) ready523 (by decide +kernel) (by decide +kernel)
theorem value542 : Target.{u} 8 21 4 1329238137067089541494669293787021318 1329258419940923069215461573465473510 :=
  C24LongNumeric.leaf r523 (by decide) (by decide) (by decide) ready523 (by decide +kernel) (by decide +kernel)
theorem value790 : Target.{u} 8 21 4 1329238137067089541494669293786497038 1329258419940920708032220619679203822 :=
  C24LongNumeric.leaf r523 (by decide) (by decide) (by decide) ready523 (by decide +kernel) (by decide +kernel)
private def r524 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,5),(3,6),2,9305638408720⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready524 : r524.valid (C28ChordBounds.chord 1329238137067089541494669293782827010)=true :=
  C28LongCover.complete r524 (C28ChordBounds.chord 1329238137067089541494669293782827010) (by decide +kernel) (C28LongCover.check_sound r524 (by decide +kernel))
theorem value524 : Target.{u} 8 21 4 1329238137067089541494669293782827010 1329238137531317056352788785978409442 :=
  C24LongNumeric.leaf r524 (by decide) (by decide) (by decide) ready524 (by decide +kernel) (by decide +kernel)
theorem value525 : Target.{u} 8 21 4 1329258419476693193165093241034113026 1329258419631435698201867664504914402 :=
  C24LongNumeric.leaf r524 (by decide) (by decide) (by decide) ready524 (by decide +kernel) (by decide +kernel)
private def r526 : Rule 8 := ⟨1,36344967696,5,484674,2,7,[⟨(2,4),581519876880⟩,⟨(2,6),581584504080⟩,⟨(2,7),577557972240⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(2,5),(4,6),2,9305656468240⟩]⟩]⟩
private theorem ready526 : r526.valid (C28ChordBounds.chord 1329258419786178202986438309758894082)=true :=
  C28LongCover.complete r526 (C28ChordBounds.chord 1329258419786178202986438309758894082) (by decide +kernel) (C28LongCover.check_sound r526 (by decide +kernel))
theorem value526 : Target.{u} 8 21 4 1329258419786178202986438309758894082 1329258419940920708023212733229695458 :=
  C24LongNumeric.leaf r526 (by decide) (by decide) (by decide) ready526 (by decide +kernel) (by decide +kernel)
private def r528 : Rule 8 := ⟨1,36344967696,5,475664,0,7,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),581516276880⟩,⟨(0,7),558669064080⟩,⟨(1,2),581519485200⟩,⟨(1,7),559223830800⟩,⟨(2,4),581518529040⟩,⟨(2,7),560885744400⟩,⟨(4,7),559228085520⟩],[⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready528 : r528.valid (C28ChordBounds.chord 1329238137067089541503677592549195778)=true :=
  C28LongCover.complete r528 (C28ChordBounds.chord 1329238137067089541503677592549195778) (by decide +kernel) (C28LongCover.check_sound r528 (by decide +kernel))
theorem value528 : Target.{u} 8 21 4 1329238137067089541503677592549195778 1329258419940920708032219932483387874 :=
  C24LongNumeric.leaf r528 (by decide) (by decide) (by decide) ready528 (by decide +kernel) (by decide +kernel)
private def r531 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),580985103120⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,5),36344967696,2,5⟩,⟨(2,7),35810193936,2,5⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,5),(2,7),1,582548275984⟩,⟨(2,5),(3,5),1,580955509264⟩,⟨(2,7),(3,5),1,573970027024⟩]⟩,⟨[⟨(3,7),35810193936,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,7),(4,6),2,9168219615760⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready531 : r531.valid (C28ChordBounds.chord 1329238137376576912499255797328117762)=true :=
  C28LongCover.complete r531 (C28ChordBounds.chord 1329238137376576912499255797328117762) (by decide +kernel) (C28LongCover.check_sound r531 (by decide +kernel))
theorem value531 : Target.{u} 8 21 4 1329238137376576912499255797330214914 1329258419940923069215461367307043298 :=
  C24LongNumeric.leaf r531 (by decide) (by decide) (by decide) ready531 (by decide +kernel) (by decide +kernel)
theorem value681 : Target.{u} 8 21 4 1329238137376576912499255797328117770 1329258419940923069179433120032358894 :=
  C24LongNumeric.leaf r531 (by decide) (by decide) (by decide) ready531 (by decide +kernel) (by decide +kernel)
private abbrev r533 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r146
private theorem ready533 : r533.valid (C28ChordBounds.chord 1329238137067089541512683829729165314)=true :=
  C24Long8Cache12Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready146
theorem value533 : Target.{u} 8 21 4 1329238137067089541512683829731262466 1329258419940920708032220069923389922 :=
  C24LongNumeric.leaf r533 (by decide) (by decide) (by decide) ready533 (by decide +kernel) (by decide +kernel)
private def r535 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,3),581519414160⟩,⟨(0,4),581516338320⟩,⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581524669200⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),581585487120⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(1,4),36344967696,1,4⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩]⟩
private theorem ready535 : r535.valid (C28ChordBounds.chord 1329238137067089541494669362502303746)=true :=
  C28LongCover.complete r535 (C28ChordBounds.chord 1329238137067089541494669362502303746) (by decide +kernel) (C28LongCover.check_sound r535 (by decide +kernel))
theorem value535 : Target.{u} 8 21 4 1329238137067089541494669362502303746 1329258419631438059322058910698570082 :=
  C24LongNumeric.leaf r535 (by decide) (by decide) (by decide) ready535 (by decide +kernel) (by decide +kernel)
private def r537 : Rule 8 := ⟨1,36344967696,5,344864,0,5,[⟨(0,2),581519479440⟩,⟨(0,3),581519414160⟩,⟨(0,4),581516338320⟩,⟨(0,5),581451269520⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581524669200⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(4,5),581524795920⟩],[]⟩
private theorem ready537 : r537.valid (C28ChordBounds.chord 1329238137067089541494669362506498050)=true :=
  C28LongCover.complete r537 (C28ChordBounds.chord 1329238137067089541494669362506498050) (by decide +kernel) (C28LongCover.check_sound r537 (by decide +kernel))
theorem value537 : Target.{u} 8 21 4 1329238137067089541494669362506498050 1329258419940923069143403979427545442 :=
  C24LongNumeric.leaf r537 (by decide) (by decide) (by decide) ready537 (by decide +kernel) (by decide +kernel)
private def r538 : Rule 8 := ⟨1,36344967696,6,8803378,2,8,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581524669200⟩,⟨(2,6),581584504080⟩,⟨(2,8),589017732720⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,6),581585487120⟩,⟨(3,8),589285119600⟩,⟨(4,5),581524795920⟩,⟨(4,8),589536777840⟩,⟨(5,6),581587710480⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,6),(5,8),2,9505083790960⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready538 : r538.valid (C28ChordBounds.chord 1329238137067089541494669362502303874)=true :=
  C28LongCover.complete r538 (C28ChordBounds.chord 1329238137067089541494669362502303874) (by decide +kernel) (C28LongCover.check_sound r538 (by decide +kernel))
theorem value538 : Target.{u} 8 21 4 1329238137067089541494669362502303874 1329258419940923069143403979427545570 :=
  C24LongNumeric.leaf r538 (by decide) (by decide) (by decide) ready538 (by decide +kernel) (by decide +kernel)
private def r540 : Rule 8 := ⟨1,36344967696,5,410401,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581519872800⟩,⟨(1,6),581583586080⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621280⟩,⟨(4,6),581586719520⟩],[]⟩
private theorem ready540 : r540.valid (C28ChordBounds.chord 1329238137067089541494669293782827014)=true :=
  C28LongCover.complete r540 (C28ChordBounds.chord 1329238137067089541494669293782827014) (by decide +kernel) (C28LongCover.check_sound r540 (by decide +kernel))
theorem value540 : Target.{u} 8 21 4 1329238137067089541494669293782827014 1329258419940923069197447174951797222 :=
  C24LongNumeric.leaf r540 (by decide) (by decide) (by decide) ready540 (by decide +kernel) (by decide +kernel)
private abbrev r543 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.r272
private theorem ready543 : r543.valid (C28ChordBounds.chord 1329238137067090722086290011194130434)=true :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.ready272
theorem value543 : Target.{u} 8 21 4 1329238137067090722086290011194130434 1329258419940924249771053356418859462 :=
  C24LongNumeric.leaf r543 (by decide) (by decide) (by decide) ready543 (by decide +kernel) (by decide +kernel)
private def r544 : Rule 8 := ⟨1,36344967696,6,6636320,0,6,[⟨(0,2),581519479440⟩,⟨(0,3),581503624080⟩,⟨(0,4),581516276880⟩,⟨(0,5),581501588880⟩,⟨(0,6),580660840080⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),580699656720⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(3,6),36344967696,3,6⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,6),(4,6),1,580783850768⟩]⟩]⟩
private theorem ready544 : r544.valid (C28ChordBounds.chord 1329238137067090722122318808213094402)=true :=
  C28LongCover.complete r544 (C28ChordBounds.chord 1329238137067090722122318808213094402) (by decide +kernel) (C28LongCover.check_sound r544 (by decide +kernel))
theorem value544 : Target.{u} 8 21 4 1329238137067090722122318808213094402 1329258419940924249807082153437823430 :=
  C24LongNumeric.leaf r544 (by decide) (by decide) (by decide) ready544 (by decide +kernel) (by decide +kernel)
private def r546 : Rule 8 := ⟨1,36344967696,7,124076833,1,7,[⟨(1,2),581519485200⟩,⟨(1,5),581501589840⟩,⟨(1,6),581583385680⟩,⟨(1,7),582255593040⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581504148240⟩,⟨(2,6),581584504080⟩,⟨(2,7),582273492240⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586592080⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(3,6),36344967696,3,6⟩,⟨(3,7),36343849296,4,7⟩],[⟨(1,4),(3,6),2,9305636050000⟩,⟨(1,4),(3,7),2,9320919549520⟩,⟨(3,6),(3,7),1,582565119248⟩]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready546 : r546.valid (C28ChordBounds.chord 1329238137067090722086290011194130466)=true :=
  C28LongCover.complete r546 (C28ChordBounds.chord 1329238137067090722086290011194130466) (by decide +kernel) (C28LongCover.check_sound r546 (by decide +kernel))
theorem value546 : Target.{u} 8 21 4 1329238137067090722086290011194130466 1329258419940924249807082290876776934 :=
  C24LongNumeric.leaf r546 (by decide) (by decide) (by decide) ready546 (by decide +kernel) (by decide +kernel)
private abbrev r547 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.r273
private theorem ready547 : r547.valid (C28ChordBounds.chord 1329238137067089541494669843538640898)=true :=
  C24Long8Cache12Imported% C28Long8Cache7 Erdos556External.TeamC28Long8.ready273
theorem value547 : Target.{u} 8 21 4 1329238137067089541494669843538640898 1329258419940924249807081741120962982 :=
  C24LongNumeric.leaf r547 (by decide) (by decide) (by decide) ready547 (by decide +kernel) (by decide +kernel)
private def r548 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),560330781840⟩,⟨(0,6),580377663120⟩,⟨(1,2),581519485200⟩,⟨(1,3),560330979600⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),580515087120⟩,⟨(3,4),581519880720⟩,⟨(3,6),560335111440⟩,⟨(4,6),580412597520⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,4),36344967696,1,4⟩],[⟨(0,3),(1,4),2,8965296100240⟩]⟩]⟩
private theorem ready548 : r548.valid (C28ChordBounds.chord 1329238137067089541494670943050268674)=true :=
  C28LongCover.complete r548 (C28ChordBounds.chord 1329238137067089541494670943050268674) (by decide +kernel) (C28LongCover.check_sound r548 (by decide +kernel))
theorem value548 : Target.{u} 8 21 4 1329238137067089541494670943050268674 1329258419940924249807082840632590758 :=
  C24LongNumeric.leaf r548 (by decide) (by decide) (by decide) ready548 (by decide +kernel) (by decide +kernel)
private def r549 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),581516276880⟩,⟨(0,6),580377663120⟩,⟨(1,2),581519485200⟩,⟨(1,3),580383884640⟩,⟨(1,4),580412577120⟩,⟨(1,6),580412336400⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),580515087120⟩,⟨(3,4),581519880720⟩,⟨(3,6),580379752800⟩,⟨(4,6),580412597520⟩],[⟨[⟨(0,3),36344967696,0,3⟩],[]⟩]⟩
private theorem ready549 : r549.valid (C28ChordBounds.chord 1329238137067089541494669843538640962)=true :=
  C28LongCover.complete r549 (C28ChordBounds.chord 1329238137067089541494669843538640962) (by decide +kernel) (C28LongCover.check_sound r549 (by decide +kernel))
theorem value549 : Target.{u} 8 21 4 1329238137067089541494669843538640962 1329258419940924249807082840632590822 :=
  C24LongNumeric.leaf r549 (by decide) (by decide) (by decide) ready549 (by decide +kernel) (by decide +kernel)
private abbrev r550 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.r357
private theorem ready550 : r550.valid (C28ChordBounds.chord 1329238137067089541494669293782302738)=true :=
  C24Long8Cache12Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.ready357
theorem value550 : Target.{u} 8 21 4 1329238137067089541494669293782302738 1329258419940923069188439838241325558 :=
  C24LongNumeric.leaf r550 (by decide) (by decide) (by decide) ready550 (by decide +kernel) (by decide +kernel)
private def r551 : Rule 8 := ⟨1,36344967696,7,124076833,1,7,[⟨(1,2),581519485200⟩,⟨(1,5),581524595520⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(2,7),555501560640⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585474880⟩,⟨(3,7),554647905600⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,5),36344967696,2,5⟩],[⟨(1,4),(2,5),2,9304411425040⟩]⟩,⟨[⟨(1,6),36344767296,4,6⟩,⟨(3,5),36344967696,3,5⟩],[⟨(1,6),(3,5),2,9305334195520⟩]⟩,⟨[⟨(1,7),36344767296,4,7⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready551 : r551.valid (C28ChordBounds.chord 1329238137067089541494669293799079954)=true :=
  C28LongCover.complete r551 (C28ChordBounds.chord 1329238137067089541494669293799079954) (by decide +kernel) (C28LongCover.check_sound r551 (by decide +kernel))
theorem value551 : Target.{u} 8 21 4 1329238137067089541494669293799079954 1329258419940923069188439838258102774 :=
  C24LongNumeric.leaf r551 (by decide) (by decide) (by decide) ready551 (by decide +kernel) (by decide +kernel)
private def r552 : Rule 8 := ⟨1,36344767296,5,484658,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581501621520⟩,⟨(2,6),581584504080⟩,⟨(2,7),582273492240⟩,⟨(3,5),581504152080⟩,⟨(3,6),581585474880⟩,⟨(3,7),582289020480⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready552 : r552.valid (C28ChordBounds.chord 1329238137067090722086290011193606162)=true :=
  C28LongCover.complete r552 (C28ChordBounds.chord 1329238137067090722086290011193606162) (by decide +kernel) (C28LongCover.check_sound r552 (by decide +kernel))
theorem value552 : Target.{u} 8 21 4 1329238137067090722086290011193606162 1329258419940924249780060555669406198 :=
  C24LongNumeric.leaf r552 (by decide) (by decide) (by decide) ready552 (by decide +kernel) (by decide +kernel)
private abbrev r553 : Rule 8 :=
  C24Long8Cache12Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.r360
private theorem ready553 : r553.valid (C28ChordBounds.chord 1329238137067089541494669293786497042)=true :=
  C24Long8Cache12Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.ready360
theorem value553 : Target.{u} 8 21 4 1329238137067089541494669293786497042 1329258419940924249780060555673600502 :=
  C24LongNumeric.leaf r553 (by decide) (by decide) (by decide) ready553 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long8
