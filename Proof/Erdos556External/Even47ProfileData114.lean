module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 114. -/
namespace Erdos556External.Even47ProfileData114

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<455 then
    if s<227 then
      if s<113 then
        if s<56 then
          if s<28 then
            if s<14 then
              if s<7 then
                if s<3 then
                  if s<1 then
                    0
                  else
                    0+1*(s-1)
                else
                  if s<5 then
                    3+3*(s-3)
                  else
                    10+5*(s-5)
              else
                if s<10 then
                  if s<8 then
                    21
                  else
                    28+8*(s-8)
                else
                  if s<12 then
                    45+10*(s-10)
                  else
                    66+12*(s-12)
            else
              if s<21 then
                if s<17 then
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
                else
                  if s<19 then
                    136+17*(s-17)
                  else
                    171+19*(s-19)
              else
                if s<24 then
                  if s<22 then
                    210
                  else
                    231+22*(s-22)
                else
                  if s<26 then
                    276+24*(s-24)
                  else
                    325+26*(s-26)
          else
            if s<42 then
              if s<35 then
                if s<31 then
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
                else
                  if s<33 then
                    465+31*(s-31)
                  else
                    528+33*(s-33)
              else
                if s<38 then
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
                else
                  if s<40 then
                    703+38*(s-38)
                  else
                    780+40*(s-40)
            else
              if s<49 then
                if s<45 then
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
                else
                  if s<47 then
                    990+45*(s-45)
                  else
                    1081+47*(s-47)
              else
                if s<52 then
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
                else
                  if s<54 then
                    1326+52*(s-52)
                  else
                    1431+54*(s-54)
        else
          if s<84 then
            if s<70 then
              if s<63 then
                if s<59 then
                  if s<57 then
                    1540
                  else
                    1596+57*(s-57)
                else
                  if s<61 then
                    1711+59*(s-59)
                  else
                    1830+61*(s-61)
              else
                if s<66 then
                  if s<64 then
                    1953
                  else
                    2016+64*(s-64)
                else
                  if s<68 then
                    2145+66*(s-66)
                  else
                    2278+68*(s-68)
            else
              if s<77 then
                if s<73 then
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
                else
                  if s<75 then
                    2628+73*(s-73)
                  else
                    2775+75*(s-75)
              else
                if s<80 then
                  if s<78 then
                    2926
                  else
                    3003+78*(s-78)
                else
                  if s<82 then
                    3160+80*(s-80)
                  else
                    3321+82*(s-82)
          else
            if s<98 then
              if s<91 then
                if s<87 then
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
                else
                  if s<89 then
                    3741+87*(s-87)
                  else
                    3916+89*(s-89)
              else
                if s<94 then
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
                else
                  if s<96 then
                    4371+94*(s-94)
                  else
                    4560+96*(s-96)
            else
              if s<105 then
                if s<101 then
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
                else
                  if s<103 then
                    5050+101*(s-101)
                  else
                    5253+103*(s-103)
              else
                if s<109 then
                  if s<107 then
                    5460+105*(s-105)
                  else
                    5671+107*(s-107)
                else
                  if s<111 then
                    5886+109*(s-109)
                  else
                    6105+111*(s-111)
      else
        if s<170 then
          if s<141 then
            if s<127 then
              if s<120 then
                if s<116 then
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
                else
                  if s<118 then
                    6670+116*(s-116)
                  else
                    6903+118*(s-118)
              else
                if s<123 then
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
                else
                  if s<125 then
                    7503+123*(s-123)
                  else
                    7750+125*(s-125)
            else
              if s<134 then
                if s<130 then
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
                else
                  if s<132 then
                    8385+130*(s-130)
                  else
                    8646+132*(s-132)
              else
                if s<137 then
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
                else
                  if s<139 then
                    9316+137*(s-137)
                  else
                    9591+139*(s-139)
          else
            if s<155 then
              if s<148 then
                if s<144 then
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
                else
                  if s<146 then
                    10296+144*(s-144)
                  else
                    10585+146*(s-146)
              else
                if s<151 then
                  if s<149 then
                    10878
                  else
                    11026+149*(s-149)
                else
                  if s<153 then
                    11325+151*(s-151)
                  else
                    11628+153*(s-153)
            else
              if s<162 then
                if s<158 then
                  if s<156 then
                    11935
                  else
                    12090+156*(s-156)
                else
                  if s<160 then
                    12403+158*(s-158)
                  else
                    12720+160*(s-160)
              else
                if s<166 then
                  if s<164 then
                    13041+162*(s-162)
                  else
                    13366+164*(s-164)
                else
                  if s<168 then
                    13695+166*(s-166)
                  else
                    14028+168*(s-168)
        else
          if s<198 then
            if s<184 then
              if s<177 then
                if s<173 then
                  if s<171 then
                    14365
                  else
                    14535+171*(s-171)
                else
                  if s<175 then
                    14878+173*(s-173)
                  else
                    15225+175*(s-175)
              else
                if s<180 then
                  if s<178 then
                    15576
                  else
                    15753+178*(s-178)
                else
                  if s<182 then
                    16110+180*(s-180)
                  else
                    16471+182*(s-182)
            else
              if s<191 then
                if s<187 then
                  if s<185 then
                    16836
                  else
                    17020+185*(s-185)
                else
                  if s<189 then
                    17391+187*(s-187)
                  else
                    17766+189*(s-189)
              else
                if s<194 then
                  if s<192 then
                    18145
                  else
                    18336+192*(s-192)
                else
                  if s<196 then
                    18721+194*(s-194)
                  else
                    19110+196*(s-196)
          else
            if s<212 then
              if s<205 then
                if s<201 then
                  if s<199 then
                    19503
                  else
                    19701+199*(s-199)
                else
                  if s<203 then
                    20100+201*(s-201)
                  else
                    20503+203*(s-203)
              else
                if s<208 then
                  if s<206 then
                    20910
                  else
                    21115+206*(s-206)
                else
                  if s<210 then
                    21528+208*(s-208)
                  else
                    21945+210*(s-210)
            else
              if s<219 then
                if s<215 then
                  if s<213 then
                    22366
                  else
                    22578+213*(s-213)
                else
                  if s<217 then
                    23005+215*(s-215)
                  else
                    23436+217*(s-217)
              else
                if s<223 then
                  if s<221 then
                    23871+219*(s-219)
                  else
                    24310+221*(s-221)
                else
                  if s<225 then
                    24753+223*(s-223)
                  else
                    25200+225*(s-225)
    else
      if s<341 then
        if s<284 then
          if s<255 then
            if s<241 then
              if s<234 then
                if s<230 then
                  if s<228 then
                    25651
                  else
                    25652+2*(s-228)
                else
                  if s<232 then
                    25657+4*(s-230)
                  else
                    25666+6*(s-232)
              else
                if s<237 then
                  if s<235 then
                    25679
                  else
                    25687+9*(s-235)
                else
                  if s<239 then
                    25706+11*(s-237)
                  else
                    25729+13*(s-239)
            else
              if s<248 then
                if s<244 then
                  if s<242 then
                    25756
                  else
                    25771+16*(s-242)
                else
                  if s<246 then
                    25804+18*(s-244)
                  else
                    25841+20*(s-246)
              else
                if s<251 then
                  if s<249 then
                    25882
                  else
                    25904+23*(s-249)
                else
                  if s<253 then
                    25951+25*(s-251)
                  else
                    26002+27*(s-253)
          else
            if s<269 then
              if s<262 then
                if s<258 then
                  if s<256 then
                    26057
                  else
                    26086+30*(s-256)
                else
                  if s<260 then
                    26147+32*(s-258)
                  else
                    26212+34*(s-260)
              else
                if s<265 then
                  if s<263 then
                    26281
                  else
                    26317+37*(s-263)
                else
                  if s<267 then
                    26392+39*(s-265)
                  else
                    26471+41*(s-267)
            else
              if s<276 then
                if s<272 then
                  if s<270 then
                    26554
                  else
                    26597+44*(s-270)
                else
                  if s<274 then
                    26686+46*(s-272)
                  else
                    26779+48*(s-274)
              else
                if s<280 then
                  if s<278 then
                    26876+50*(s-276)
                  else
                    26977+52*(s-278)
                else
                  if s<282 then
                    27082+54*(s-280)
                  else
                    27191+56*(s-282)
        else
          if s<312 then
            if s<298 then
              if s<291 then
                if s<287 then
                  if s<285 then
                    27304
                  else
                    27362+59*(s-285)
                else
                  if s<289 then
                    27481+61*(s-287)
                  else
                    27604+63*(s-289)
              else
                if s<294 then
                  if s<292 then
                    27731
                  else
                    27796+66*(s-292)
                else
                  if s<296 then
                    27929+68*(s-294)
                  else
                    28066+70*(s-296)
            else
              if s<305 then
                if s<301 then
                  if s<299 then
                    28207
                  else
                    28279+73*(s-299)
                else
                  if s<303 then
                    28426+75*(s-301)
                  else
                    28577+77*(s-303)
              else
                if s<308 then
                  if s<306 then
                    28732
                  else
                    28811+80*(s-306)
                else
                  if s<310 then
                    28972+82*(s-308)
                  else
                    29137+84*(s-310)
          else
            if s<326 then
              if s<319 then
                if s<315 then
                  if s<313 then
                    29306
                  else
                    29392+87*(s-313)
                else
                  if s<317 then
                    29567+89*(s-315)
                  else
                    29746+91*(s-317)
              else
                if s<322 then
                  if s<320 then
                    29929
                  else
                    30022+94*(s-320)
                else
                  if s<324 then
                    30211+96*(s-322)
                  else
                    30404+98*(s-324)
            else
              if s<333 then
                if s<329 then
                  if s<327 then
                    30601
                  else
                    30701+101*(s-327)
                else
                  if s<331 then
                    30904+103*(s-329)
                  else
                    31111+105*(s-331)
              else
                if s<337 then
                  if s<335 then
                    31322+107*(s-333)
                  else
                    31537+109*(s-335)
                else
                  if s<339 then
                    31756+111*(s-337)
                  else
                    31979+113*(s-339)
      else
        if s<398 then
          if s<369 then
            if s<355 then
              if s<348 then
                if s<344 then
                  if s<342 then
                    32206
                  else
                    32321+116*(s-342)
                else
                  if s<346 then
                    32554+118*(s-344)
                  else
                    32791+120*(s-346)
              else
                if s<351 then
                  if s<349 then
                    33032
                  else
                    33154+123*(s-349)
                else
                  if s<353 then
                    33401+125*(s-351)
                  else
                    33652+127*(s-353)
            else
              if s<362 then
                if s<358 then
                  if s<356 then
                    33907
                  else
                    34036+130*(s-356)
                else
                  if s<360 then
                    34297+132*(s-358)
                  else
                    34562+134*(s-360)
              else
                if s<365 then
                  if s<363 then
                    34831
                  else
                    34967+137*(s-363)
                else
                  if s<367 then
                    35242+139*(s-365)
                  else
                    35521+141*(s-367)
          else
            if s<383 then
              if s<376 then
                if s<372 then
                  if s<370 then
                    35804
                  else
                    35947+144*(s-370)
                else
                  if s<374 then
                    36236+146*(s-372)
                  else
                    36529+148*(s-374)
              else
                if s<379 then
                  if s<377 then
                    36826
                  else
                    36976+151*(s-377)
                else
                  if s<381 then
                    37279+153*(s-379)
                  else
                    37586+155*(s-381)
            else
              if s<390 then
                if s<386 then
                  if s<384 then
                    37897
                  else
                    38054+158*(s-384)
                else
                  if s<388 then
                    38371+160*(s-386)
                  else
                    38692+162*(s-388)
              else
                if s<394 then
                  if s<392 then
                    39017+164*(s-390)
                  else
                    39346+166*(s-392)
                else
                  if s<396 then
                    39679+168*(s-394)
                  else
                    40016+170*(s-396)
        else
          if s<426 then
            if s<412 then
              if s<405 then
                if s<401 then
                  if s<399 then
                    40357
                  else
                    40529+173*(s-399)
                else
                  if s<403 then
                    40876+175*(s-401)
                  else
                    41227+177*(s-403)
              else
                if s<408 then
                  if s<406 then
                    41582
                  else
                    41761+180*(s-406)
                else
                  if s<410 then
                    42122+182*(s-408)
                  else
                    42487+184*(s-410)
            else
              if s<419 then
                if s<415 then
                  if s<413 then
                    42856
                  else
                    43042+187*(s-413)
                else
                  if s<417 then
                    43417+189*(s-415)
                  else
                    43796+191*(s-417)
              else
                if s<422 then
                  if s<420 then
                    44179
                  else
                    44372+194*(s-420)
                else
                  if s<424 then
                    44761+196*(s-422)
                  else
                    45154+198*(s-424)
          else
            if s<440 then
              if s<433 then
                if s<429 then
                  if s<427 then
                    45551
                  else
                    45751+201*(s-427)
                else
                  if s<431 then
                    46154+203*(s-429)
                  else
                    46561+205*(s-431)
              else
                if s<436 then
                  if s<434 then
                    46972
                  else
                    47179+208*(s-434)
                else
                  if s<438 then
                    47596+210*(s-436)
                  else
                    48017+212*(s-438)
            else
              if s<447 then
                if s<443 then
                  if s<441 then
                    48442
                  else
                    48656+215*(s-441)
                else
                  if s<445 then
                    49087+217*(s-443)
                  else
                    49522+219*(s-445)
              else
                if s<451 then
                  if s<449 then
                    49961+221*(s-447)
                  else
                    50404+223*(s-449)
                else
                  if s<453 then
                    50851+225*(s-451)
                  else
                    51302+227*(s-453)
  else
    if s<682 then
      if s<568 then
        if s<511 then
          if s<483 then
            if s<469 then
              if s<462 then
                if s<458 then
                  if s<456 then
                    51653
                  else
                    51772+120*(s-456)
                else
                  if s<460 then
                    52012+120*(s-458)
                  else
                    52252+121*(s-460)
              else
                if s<465 then
                  52494+121*(s-462)
                else
                  52858+122*(s-465)
            else
              if s<476 then
                if s<472 then
                  53347+123*(s-469)
                else
                  53716+124*(s-472)
              else
                if s<479 then
                  54212+125*(s-476)
                else
                  if s<481 then
                    54587+125*(s-479)
                  else
                    54838+126*(s-481)
          else
            if s<497 then
              if s<490 then
                if s<486 then
                  if s<484 then
                    55090
                  else
                    55216+127*(s-484)
                else
                  if s<488 then
                    55470+127*(s-486)
                  else
                    55724+128*(s-488)
              else
                if s<493 then
                  55980+128*(s-490)
                else
                  56365+129*(s-493)
            else
              if s<504 then
                if s<500 then
                  56882+130*(s-497)
                else
                  57272+131*(s-500)
              else
                if s<507 then
                  57796+132*(s-504)
                else
                  if s<509 then
                    58192+132*(s-507)
                  else
                    58457+133*(s-509)
        else
          if s<539 then
            if s<525 then
              if s<518 then
                if s<514 then
                  if s<512 then
                    58723
                  else
                    58856+134*(s-512)
                else
                  if s<516 then
                    59124+134*(s-514)
                  else
                    59392+135*(s-516)
              else
                if s<521 then
                  59662+135*(s-518)
                else
                  60068+136*(s-521)
            else
              if s<532 then
                if s<528 then
                  60613+137*(s-525)
                else
                  61024+138*(s-528)
              else
                if s<535 then
                  61576+139*(s-532)
                else
                  if s<537 then
                    61993+139*(s-535)
                  else
                    62272+140*(s-537)
          else
            if s<553 then
              if s<546 then
                if s<542 then
                  if s<540 then
                    62552
                  else
                    62692+141*(s-540)
                else
                  if s<544 then
                    62974+141*(s-542)
                  else
                    63256+142*(s-544)
              else
                if s<549 then
                  63540+142*(s-546)
                else
                  63967+143*(s-549)
            else
              if s<560 then
                if s<556 then
                  64540+144*(s-553)
                else
                  64972+145*(s-556)
              else
                if s<564 then
                  65552+146*(s-560)
                else
                  66136+147*(s-564)
      else
        if s<625 then
          if s<596 then
            if s<582 then
              if s<575 then
                if s<571 then
                  66724+148*(s-568)
                else
                  if s<573 then
                    67168+148*(s-571)
                  else
                    67465+149*(s-573)
              else
                if s<578 then
                  if s<576 then
                    67763
                  else
                    67912+150*(s-576)
                else
                  if s<580 then
                    68212+150*(s-578)
                  else
                    68512+151*(s-580)
            else
              if s<589 then
                if s<585 then
                  68814+151*(s-582)
                else
                  69268+152*(s-585)
              else
                if s<592 then
                  69877+153*(s-589)
                else
                  70336+154*(s-592)
          else
            if s<610 then
              if s<603 then
                if s<599 then
                  70952+155*(s-596)
                else
                  if s<601 then
                    71417+155*(s-599)
                  else
                    71728+156*(s-601)
              else
                if s<606 then
                  if s<604 then
                    72040
                  else
                    72196+157*(s-604)
                else
                  if s<608 then
                    72510+157*(s-606)
                  else
                    72824+158*(s-608)
            else
              if s<617 then
                if s<613 then
                  73140+158*(s-610)
                else
                  73615+159*(s-613)
              else
                if s<621 then
                  74252+160*(s-617)
                else
                  74893+161*(s-621)
        else
          if s<653 then
            if s<639 then
              if s<632 then
                if s<628 then
                  75538+162*(s-625)
                else
                  76024+163*(s-628)
              else
                if s<635 then
                  76676+164*(s-632)
                else
                  if s<637 then
                    77168+164*(s-635)
                  else
                    77497+165*(s-637)
            else
              if s<646 then
                if s<642 then
                  if s<640 then
                    77827
                  else
                    77992+166*(s-640)
                else
                  if s<644 then
                    78324+166*(s-642)
                  else
                    78656+167*(s-644)
              else
                if s<649 then
                  78990+167*(s-646)
                else
                  79492+168*(s-649)
          else
            if s<667 then
              if s<660 then
                if s<656 then
                  80165+169*(s-653)
                else
                  80672+170*(s-656)
              else
                if s<663 then
                  81352+171*(s-660)
                else
                  if s<665 then
                    81865+171*(s-663)
                  else
                    82208+172*(s-665)
            else
              if s<674 then
                if s<670 then
                  if s<668 then
                    82552
                  else
                    82724+173*(s-668)
                else
                  if s<672 then
                    83070+173*(s-670)
                  else
                    83416+174*(s-672)
              else
                if s<678 then
                  if s<676 then
                    83764+174*(s-674)
                  else
                    84112+175*(s-676)
                else
                  if s<680 then
                    84462+175*(s-678)
                  else
                    84812+176*(s-680)
    else
      if s<796 then
        if s<739 then
          if s<710 then
            if s<696 then
              if s<689 then
                if s<685 then
                  85164+176*(s-682)
                else
                  85693+177*(s-685)
              else
                if s<692 then
                  86402+178*(s-689)
                else
                  86936+179*(s-692)
            else
              if s<703 then
                if s<699 then
                  87652+180*(s-696)
                else
                  if s<701 then
                    88192+180*(s-699)
                  else
                    88553+181*(s-701)
              else
                if s<706 then
                  if s<704 then
                    88915
                  else
                    89096+182*(s-704)
                else
                  if s<708 then
                    89460+182*(s-706)
                  else
                    89824+183*(s-708)
          else
            if s<724 then
              if s<717 then
                if s<713 then
                  90190+183*(s-710)
                else
                  90740+184*(s-713)
              else
                if s<720 then
                  91477+185*(s-717)
                else
                  92032+186*(s-720)
            else
              if s<731 then
                if s<727 then
                  92776+187*(s-724)
                else
                  if s<729 then
                    93337+187*(s-727)
                  else
                    93712+188*(s-729)
              else
                if s<735 then
                  if s<733 then
                    94088+188*(s-731)
                  else
                    94465+189*(s-733)
                else
                  if s<737 then
                    94843+189*(s-735)
                  else
                    95222+190*(s-737)
        else
          if s<767 then
            if s<753 then
              if s<746 then
                if s<742 then
                  if s<740 then
                    95602
                  else
                    95792+191*(s-740)
                else
                  if s<744 then
                    96174+191*(s-742)
                  else
                    96556+192*(s-744)
              else
                if s<749 then
                  96940+192*(s-746)
                else
                  97517+193*(s-749)
            else
              if s<760 then
                if s<756 then
                  98290+194*(s-753)
                else
                  98872+195*(s-756)
              else
                if s<763 then
                  99652+196*(s-760)
                else
                  if s<765 then
                    100240+196*(s-763)
                  else
                    100633+197*(s-765)
          else
            if s<781 then
              if s<774 then
                if s<770 then
                  if s<768 then
                    101027
                  else
                    101224+198*(s-768)
                else
                  if s<772 then
                    101620+198*(s-770)
                  else
                    102016+199*(s-772)
              else
                if s<777 then
                  102414+199*(s-774)
                else
                  103012+200*(s-777)
            else
              if s<788 then
                if s<784 then
                  if s<782 then
                    103813
                  else
                    104033+223*(s-782)
                else
                  if s<786 then
                    104479+223*(s-784)
                  else
                    104925+224*(s-786)
              else
                if s<792 then
                  if s<790 then
                    105373+224*(s-788)
                  else
                    105822+225*(s-790)
                else
                  if s<794 then
                    106272+225*(s-792)
                  else
                    106722+226*(s-794)
      else
        if s<853 then
          if s<824 then
            if s<810 then
              if s<803 then
                if s<799 then
                  if s<797 then
                    107173
                  else
                    107400+226*(s-797)
                else
                  107852+227*(s-799)
              else
                if s<806 then
                  if s<804 then
                    108761
                  else
                    108988+228*(s-804)
                else
                  if s<808 then
                    109444+229*(s-806)
                  else
                    109901+229*(s-808)
            else
              if s<817 then
                if s<813 then
                  if s<811 then
                    110359
                  else
                    110588+230*(s-811)
                else
                  111048+230*(s-813)
              else
                if s<820 then
                  111969+231*(s-817)
                else
                  if s<822 then
                    112662+232*(s-820)
                  else
                    113125+233*(s-822)
          else
            if s<838 then
              if s<831 then
                if s<827 then
                  if s<825 then
                    113590
                  else
                    113822+233*(s-825)
                else
                  if s<829 then
                    114288+233*(s-827)
                  else
                    114754+234*(s-829)
              else
                if s<834 then
                  115222+234*(s-831)
                else
                  115925+235*(s-834)
            else
              if s<845 then
                if s<841 then
                  116865+236*(s-838)
                else
                  if s<843 then
                    117573+237*(s-841)
                  else
                    118046+237*(s-843)
              else
                if s<849 then
                  if s<847 then
                    118520+237*(s-845)
                  else
                    118995+238*(s-847)
                else
                  if s<851 then
                    119471+238*(s-849)
                  else
                    119947+239*(s-851)
        else
          if s<881 then
            if s<867 then
              if s<860 then
                if s<856 then
                  120425+239*(s-853)
                else
                  121143+240*(s-856)
              else
                if s<863 then
                  if s<861 then
                    122104
                  else
                    122344+241*(s-861)
                else
                  if s<865 then
                    122826+242*(s-863)
                  else
                    123310+241*(s-865)
            else
              if s<874 then
                if s<870 then
                  if s<868 then
                    123794
                  else
                    124036+243*(s-868)
                else
                  if s<872 then
                    124521+243*(s-870)
                  else
                    125008+243*(s-872)
              else
                if s<877 then
                  125495+244*(s-874)
                else
                  126227+245*(s-877)
          else
            if s<895 then
              if s<888 then
                if s<884 then
                  127207+246*(s-881)
                else
                  if s<886 then
                    127945+246*(s-884)
                  else
                    128437+247*(s-886)
              else
                if s<891 then
                  if s<889 then
                    128931
                  else
                    129178+248*(s-889)
                else
                  129673+248*(s-891)
            else
              if s<902 then
                if s<898 then
                  130666+249*(s-895)
                else
                  if s<900 then
                    131413+249*(s-898)
                  else
                    131912+250*(s-900)
              else
                if s<906 then
                  if s<904 then
                    132412+251*(s-902)
                  else
                    132913+251*(s-904)
                else
                  if s<908 then
                    133415+251*(s-906)
                  else
                    133918+252*(s-908)

private theorem slice_0 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 910 32 (row 114 values) 28=true := by decide +kernel

private theorem rows : (List.range (order 114+1)).all (row 114 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<29 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28

theorem profile : Nonempty (Profile 114) :=
  profile_from_rows 114 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData114
