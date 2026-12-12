### Do bid and performance securities use the same price base?

Under Arts. 26 and 58 of the Regulations for the Implementation of the Tendering and Bidding Law, assume both securities are required. A CNY 10 million project estimate gives a CNY 200,000 bid security ceiling. A CNY 8 million awarded contract gives a CNY 800,000 performance security ceiling. The [amount check](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderAmounts.lean) flags one fen above either ceiling. A CNY 900,000 performance security exceeds its limit even though the estimate is higher.

### How can two seconds affect a bid security refund?

Under Art. 35, assume the inviting party collected the security and received written withdrawal one second before the deadline. The security must be returned within five days. If day 6 is the verified last day, payment on day 6 is timely and on day 7 is late. For rescission one second after the deadline, the inviting party may retain the security. The [refund model](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderSecurityReturn.lean) distinguishes an exact tie from missing receipt evidence.

### Which bids are affected when one member joins two consortia?

Under Art. 37, if A–B and B–C bid for the same project, both bids are invalid because B participates twice. An unrelated solo bid from D is unaffected. Separately, listing prequalified A–B as B–A leaves membership unchanged. Substituting C for B triggers the [membership change rule](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderConsortia.lean).

### Can a bid be rejected for departing from the reference price?

Under Arts. 27, 50 and 51, assume verified cost of CNY 800,000, a ceiling of CNY 1 million and a reference price of CNY 1.2 million. A CNY 900,000 bid cannot be rejected solely for deviating from that reference. The [price check](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderAmounts.lean) finds neither ground at either endpoint. One fen below cost or above the ceiling triggers rejection.

### What if four applicants qualify but only two bidders remain at opening?

Under Arts. 19, 36 and 44, an initial tender with only two successful prequalification applicants requires retendering. Even if four qualify, only two bidders at opening preclude opening and require retendering. The [headcount check](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderOpening.lean) counts each bidder once. A duplicate cannot make three, and reaching three clears only this numerical test.

### How do three reply days affect the ten-day complaint period?

Under Arts. 22, 44, 54 and 60, assume a lawful objection to the tender documents, a verified next-day start after actual or constructive knowledge and no other extension. Four counted days, three excluded reply days and six more counted days reach the ten-day limit. The next counted day is late. The [complaint model](../../../../CnLaw/Semantics/Economic/MarketRegulation/TenderComplaint.lean) excludes overlapping dates only once. Failure to raise a required prior objection remains a barrier even within ten days.

### After a CNY 60,000 addition to a CNY 1 million contract, is another CNY 40,000 within the cap?

Government Procurement Law Arts. 31(3) and 49 set separate conditions for single-source additions and supplementary contracts during performance. The [amount model](../../../../CnLaw/Semantics/Economic/MarketRegulation/ProcurementAdditions.lean) totals entries for the same original contract under each route. CNY 60,000 plus CNY 40,000 reaches 10% exactly. One more fen exceeds the cap. Even at 5%, changing the supplier for a single-source addition or changing other contract terms for a supplement fails the relevant test. These caps cannot be assumed to stack.

### Does the lower-priced same-brand bid always qualify for recommendation?

Under Ministry of Finance Order No. 87, Art. 31, assume a single product under one contract. Same-brand bidders A and B pass qualification and conformity checks. Their verified prices are CNY 90 and 100 and their scores are 85 and 92, respectively. Under the lowest evaluated price method A enters evaluation and B’s bid is invalid. Under comprehensive scoring B qualifies for recommendation and A is excluded from candidacy. The [same-brand model](../../../../CnLaw/Semantics/Economic/MarketRegulation/ProcurementSameBrand.lean) leaves ties to the tender documents or, where silent, a random draw.

### Must procurement restart whenever a supplier challenge succeeds?

Under Ministry of Finance Order No. 94, Art. 16, assume a successful challenge that may affect the outcome. If lawful amendment of the procurement documents allows procurement to continue, it continues after amendment. For a challenge to the result, another supplier must be chosen if the statutory number of qualified suppliers is met and another qualified candidate can lawfully be selected. Changing only the count to below that threshold makes the [challenge model](../../../../CnLaw/Semantics/Economic/MarketRegulation/ProcurementChallenge.lean) require a restart. An actual change in outcome caused by the reply also requires a written report to the finance department at the same level.

### Must a qualifying complaint wait five working days for acceptance?

Under Ministry of Finance Order No. 94, Arts. 18–21 and 42, a complaint within scope and jurisdiction with all materials and conditions satisfied is accepted upon receipt. Examination adds no extra days to notice deadlines. The [intake model](../../../../CnLaw/Semantics/Economic/MarketRegulation/ProcurementComplaint.lean) excludes the receipt day and uses a verified calendar. Sending the reply notice and complaint copies on working day eight is timely. Day nine is late. A sole defect in complaint content calls for a single written correction notice within five working days of receipt. Lack of jurisdiction alone requires written direction to file with the competent department within three working days, with the start date separately verified.
